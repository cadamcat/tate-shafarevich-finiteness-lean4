-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Interface
public import OAI.NumberTheory.ShaAV.Seed.Small.API
public import OAI.NumberTheory.ShaAV.Seed.Trap.API
public import OAI.NumberTheory.ShaAV.Seed.Volume.API
public import OAI.NumberTheory.ShaAV.Torus.API
import OAI.NumberTheory.ShaAV.Seed.Auxiliary.PrepField
import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Pads
import OAI.NumberTheory.ShaAV.Seed.Ram.Sampling
import OAI.NumberTheory.ShaAV.Seed.SecCRT
import OAI.NumberTheory.ShaAV.Twist.Bounds
import OAI.NumberTheory.ShaFiniteness.Pad.Global
import OAI.NumberTheory.HeckeWeil.Money


namespace SAV.Auxiliary

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Module Real Filter

attribute [local instance] pads

section

variable [MetricKit] [TorusKit] [SeedSmall.Theory]
  (X : AV) [X.Standard] [X.Algebraic] (F : Amb) [NumberField F] (d : X.Defined F)

set_option maxHeartbeats 4000000 in
/-- The spanning input uses any low-cost field defining the twisted zero.
Crucially the sections produced are defined already over `F`; the field
used here need **not** occur in subsequent field constructions. -/
private theorem small_span :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m →
      ∀ (T : Twist (X.auto d)), T.Killed m →
      ∀ V : Amb, F ≤ V → ∀ H : ℝ, C * (1 + log m)^2 ≤ H →
        X.sec m 1 ≤ Submodule.span ℂ {b | X.SmallSec m 1 T.actAll V H b} := by
  (set_option maxRecDepth 20000 in set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6
   have q1 := @SeedSmall.Theory.small_span qi3 _ qi4 qi5 _ qi6 d
   have q4 := @IsScalarTower.rat ℚ ℂ Rat.instDivisionRing.toRing Complex.addCommGroup ((NormedAlgebra.toNormedSpace ℂ).toModule) Semiring.toModule ((NormedAlgebra.toNormedSpace ℂ).toModule)
   have q11 := @instIsDirectedOrder _ _ _ instIsOrderedRing instArchimedean
   have q12 := @atTop_neBot _ _ q11 (@instNonemptyOfInhabited ℝ Real.instInhabited)
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log 1)
   have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q34
   have q38 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ log_one
   have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 570630000 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q41
   have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q46
   have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880000 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q51
   have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 565839909 565839909 1
   have q66 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 2
   have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 570630000 816390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q77
   have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 816390000 570630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q83
   have q89 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
   have q93 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q51
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
   have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q152
   have q156 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 117355692 10000 1
   have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 48045692 10000 1
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q276
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 40960000 (log 1)
   have q451 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5091182200000 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1) _ q451
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3528811940324 1
   have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5091182200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q472
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5091182200000 5091346040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q477
   have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5091916670000 5090611570000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q483
   have q490 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5091346040000 570630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q491 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1) _ q490
   have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q46
   have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 81920000 (log 1)
   have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5091346040000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1) _ q514
   have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log 1)
   have q533 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
   have q566 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1602429480000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q567 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1) _ q566
   have q571 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q572 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q571
   have q577 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q578 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q577
   have q604 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1110672261964 1
   have q605 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q604
   have q609 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1602429480000 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q609
   have q618 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1602660650000 1602239270000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q619 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q618
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1602470440000 190210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1) _ q625
   have q630 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q571
   have q637 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q577
   have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1602470440000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1) _ q647
   have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log 1)
   have q704 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q703
   have q705 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1) _ q704
   have q711 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) _ q566
   have q712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1) _ q711
   have q746 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) _ q609
   have q747 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q746
   have q752 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) _ q618
   have q753 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q752
   have q759 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) _ q625
   have q760 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1) _ q759
   have q775 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q703
   have q776 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1) _ q775
   have q785 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log 1)) _ q647
   have q786 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1) _ q785
   have q850 := fun (q2 : ℝ) (q3 : 0 < q2 ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (T : Twist
     (AV.auto X d)), Twist.Killed T n → ∀ (K : Amb) [inst : NumberField ↥K], F ≤ K → Action.Defined T.toAction K 0 → Submodule.span ℂ {f | AV.SmallSec X n 1 (Action.actAll T.toAction) F (q2 * (1 + log (Nat.cast n)) + log (Nat.cast
                                                                                                                                         (finrank ℚ ↥K)) + adelicCost ↥K + 1) f} = AV.sec X n 1) =>
     have q727 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log q2) :); have q848 := (fun (q5 : 0 < q2) (q6 : ∀ (n : ℕ), 2 ≤ n → ∀ (T : Twist
     (AV.auto X d)), Twist.Killed T n → ∀ (K : Amb) [inst : NumberField ↥K], F ≤ K → Action.Defined T.toAction K 0 → Submodule.span ℂ {f | AV.SmallSec X n 1 (Action.actAll T.toAction) F (q2 * (1 + log (Nat.cast n)) + log (Nat.cast
                                                                                                                                         (finrank ℚ ↥K)) + adelicCost ↥K + 1) f} = AV.sec X n 1) => have q846 := (fun (q7 : ℝ) (q8 : OfNat.ofNat
     (nat_lit 1) ≤ q7 ∧ ∀ (m : ℕ), OfNat.ofNat (nat_lit 0) < m → ∀ (T : Twist (AV.auto X d)), Twist.Killed T m → ∃ (K : Amb) (x : NumberField ↥K), F ≤ K ∧ Action.Defined T.toAction K (OfNat.ofNat (nat_lit 0)) ∧ log (Nat.cast
     (finrank ℚ ↥K)) ≤ q7 * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ∧ adelicCost ↥K ≤ q7 * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ^ OfNat.ofNat (nat_lit 2)) => have q14 := (Eventually.and (@eventually_ge_atTop ℝ instPreorder q2)
     (@eventually_ge_atTop ℝ instPreorder q7) :); have q15 := (Eventually.and (@eventually_ge_atTop ℝ instPreorder 100) q14 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log q7) :);
     have q598 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log q7) :); have q844 := (fun (q9 : 1 ≤ q7) (q10 : ∀ (m : ℕ), OfNat.ofNat (nat_lit 0) < m → ∀ (T : Twist (AV.auto X d)), Twist.Killed T m → ∃ (K : Amb)
     (x : NumberField ↥K), F ≤ K ∧ Action.Defined T.toAction K (OfNat.ofNat (nat_lit 0)) ∧ log (Nat.cast (finrank ℚ ↥K)) ≤ q7 * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ∧ adelicCost ↥K ≤ q7 * (OfNat.ofNat (nat_lit 1) + log
     (Nat.cast m)) ^ OfNat.ofNat (nat_lit 2)) => have q173 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q9 :); have q842 := (fun (q16 : ℝ) (q17 : 100 ≤ q16 ∧ q2 ≤ q16 ∧ q7 ≤ q16) =>
     have q23 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 122880000 (log q16) :); have q24 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3))) _ q23 :);
     have q25 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q24 :); have q26 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909
     (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ q25 :);
     have q27 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 3 (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
     (log q16) q26 :); have q28 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (q16 ^ 3)) :); have q29 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) _ q28 :);
     have q30 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q29 :); have q31 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909
     (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ q30 :);
     have q32 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q16 3) :); have q33 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q27 q31 q32 :);
     have q36 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909 (q16 ^ 3)) _ q35 :);
     have q37 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q36 :);
     have q39 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payZero 40960000 _) q38 :); have q40 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q33 q39 :);
     have q43 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909 (q16 ^ 3)) _ q42 :);
     have q44 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q43 :); have q45 := (OAI.NumberTheory.HeckeWeil.Money.payScale 122880000 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 570630000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q44 :); have q48 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) _ q47 :); have q49 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909
     (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q48 :);
     have q50 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q45 q49 :); have q53 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) _ q52 :); have q54 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 570630000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q53 :); have q55 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q50 q54 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl)) :); have q56 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 565839909 (q16 ^ 3) :); have q57 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1) _ q56 :); have q58 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 570630000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q57 :); have q59 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q58 :); have q61 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (q16 ^ 3)) _ q60 :);
     have q62 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 570630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q61 :);
     have q63 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q62 :);
     have q64 := (OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q16 3 :); have q65 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16 :); have q67 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q65 q66 :);
     have q68 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q16 2 :); have q69 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q67 q68 :); have q70 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q64 q69 :);
     have q71 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q70 :); have q79 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (q16 ^ 3)) _ q78 :); have q80 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q79 :); have q81 := (OAI.NumberTheory.HeckeWeil.Money.payScale 81639 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 570630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 1387020000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q80 :); have q82 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 81639 6931 _ _ _ q63) q81 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower :); have q85 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (q16 ^ 3)) _ q84 :); have q86 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q85 :); have q87 := (OAI.NumberTheory.HeckeWeil.Money.payScale 30000 19021 (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 1387020000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q86 :); have q88 := (OAI.NumberTheory.HeckeWeil.Money.payScale 30000 4096 (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ q46))) :); have q90 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q87 q88 q89 :); have q91 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q82 q90 :);
     have q94 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q93 q65 :); have q98 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) _ q97 :); have q99 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q98 :);
     have q100 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3))) _ q23 :); have q101 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q100 :);
     have q102 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q101 :); have q104 := (OAI.NumberTheory.HeckeWeil.Money.DB.oddSame q16 1 :);
     have q108 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log q16)) _ q28 :); have q109 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q108 :);
     have q110 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 565839909 1 + OAI.NumberTheory.HeckeWeil.Money.scale 565839909 (q16 ^ 3) + (OAI.NumberTheory.HeckeWeil.Money.scale 816390000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q109 :); have q111 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q36 :); have q554 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 61440000 (log q16) :); have q555 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3))) _ q554 :); have q560 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log (q16 ^ 3)) :); have q561 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) _ q560 :); have q641 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log q16) :); have q642 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3))) _ q641 :); have q654 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 20480000 (log q16) :); have q655 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3))) _ q654 :); have q840 := (fun (q18 : 100 ≤ q16) (q19 : q2 ≤ q16 ∧ q7 ≤ q16) => have q95 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q94 q18 :);
     have q96 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q92 q95 :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q99 q102 q96 :); have q105 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q92 q95 :);
     have q106 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q104 q105 :); have q117 := (fun (q22 : ¬1 ≤ q16 ^ 3) => have q72 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q71 q22 :);
     have q73 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q72 :); have q74 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q59 q63 q73 :); have q75 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q55 q74 :);
     have q76 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q40 q75 :); have q107 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q106 q73 :); have q112 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q110 q111 q107 :);
     have q113 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 565839908 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 565839909 _)
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 565839909 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 565839909 _ _ _ _ q57)) (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q16 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.oddSame q16 1)
     (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q16 q92 q95))) q112 :); have q114 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q103 q113 :); have q115 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q91 q114 :);
     have q116 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q76 q115 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q116 :) :); have q838 := (fun (q20 : q2 ≤ q16) (q21 : q7 ≤ q16) =>
     have q667 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q173 q21 :); have q801 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q5 q20 :); have q836 := (fun (q118 : ℕ) (q119 : 2 ≤ q118) (q120 : Twist (AV.auto X d))
     (q121 : Twist.Killed q120 q118) (q122 : Amb) (q123 : F ≤ q122) (q124 : ℝ) (q125 : q16 ^ 3 * (1 + log (Nat.cast q118)) ^ 2 ≤ q124) => have q127 := (Decidable.byContradiction (fun (q126 : ¬0 < q118) => (by omega : False)) :);
     have q142 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 (log (1 + log (Nat.cast q118))) :); have q147 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log ((1 + log (Nat.cast q118)) ^ 2)) :);
     have q148 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q147 :); have q149 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)))) _ q148 :);
     have q159 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log (q7 * (1 + log (Nat.cast q118)))) :); have q160 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1
     (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q7))) _ q159 :); have q161 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q160 :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     ((1 + log (Nat.cast q118)) ^ 2 * q7))) _ q163 :); have q165 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log (Nat.cast q118))))) _ q164 :);
     have q166 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q165 :); have q168 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log (1 + log (Nat.cast q118))) :); have q180 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118))) _ q179 :); have q181 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (1 + log
     (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q180 :); have q182 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log (Nat.cast q118)) :);
     have q183 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1) _ q182 :); have q184 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000
     (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q183 :); have q185 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q181 q184 :);
     have q187 := (OAI.NumberTheory.HeckeWeil.Money.payScale 16932 6931 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log
     (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (OAI.NumberTheory.HeckeWeil.Money.scale 117355692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117355692 _))) :);
     have q188 := (OAI.NumberTheory.HeckeWeil.Money.payScale 16932 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log
     (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 338640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 169320000 _))) :); have q191 := (OAI.NumberTheory.HeckeWeil.Money.payScale 16931 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 338640000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169330000 169310000 _))) :); have q192 := (OAI.NumberTheory.HeckeWeil.Money.payScale 16931 6932
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169330000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log
     (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117365692 _))) :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000
     (1 + log (Nat.cast q118))) _ q194 :); have q196 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118))) _ q195 :);
     have q197 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q183 :); have q199 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (1 + log (Nat.cast q118)) :); have q200 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q199 :); have q201 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast q118))) _ q200 :); have q202 := (OAI.NumberTheory.HeckeWeil.Money.payZero 10000
     (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (1 + log
     (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) :); have q209 := (fun (q174 : 1 + log (Nat.cast q118) = 1 + log (Nat.cast q118))
     (q175 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q176 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q177 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ log (Nat.cast q118)) =>
     have q186 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q185 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q174) :); have q189 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q187 q188 q175 :);
     have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q186 q189 :); have q193 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q191 q192 q176 :);
     have q198 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q196 q197 q177 :); have q207 := (fun (q178 : 1 + log (Nat.cast q118) ≤ 0) => have q203 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q201 q202 q178 :);
     have q204 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q198 q203 :); have q205 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q193 q204 :); have q206 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q190 q205 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q206 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q207 :) :); have q210 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (1 + log (Nat.cast q118)) :);
     have q213 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast q118) :); have q214 := (OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q212 q213 :);
     have q215 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q214 q119 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q211 q215 :);
     have q217 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q209 q210 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q216 :);
     have q218 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q173 q217 :); have q219 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q218 :); have q220 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q219 :);
     have q222 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) :); have q223 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7)) _ q222 :);
     have q224 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log (Nat.cast q118))))) _ q223 :); have q225 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q224 :);
     have q227 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q217 :); have q228 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q227 q173 :); have q229 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q228 :);
     have q233 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (1 + log (Nat.cast q118))) :); have q237 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.right (1 + log (Nat.cast q118)) :);
     have q244 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118))) _ q243 :); have q245 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q244 :);
     have q246 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48055692 1) _ q182 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000
     (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q246 :); have q248 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q245 q247 :);
     have q250 := (OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log
     (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) :);
     have q251 := (OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log
     (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) :); have q254 := (OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 138640000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) :); have q255 := (OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69330000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (1 + log
     (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) :); have q258 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000
     (1 + log (Nat.cast q118))) _ q257 :); have q259 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast q118))) _ q258 :);
     have q260 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ q182 :); have q261 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000
     (1 + log (Nat.cast q118)) + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q260 :); have q268 := (fun (q238 : 1 + log (Nat.cast q118) = 1 + log (Nat.cast q118))
     (q239 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q240 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q241 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ log (Nat.cast q118)) =>
     have q249 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q248 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ q199))
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q238) :); have q252 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q250 q251 q239 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q249 q252 :);
     have q256 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q254 q255 q240 :); have q262 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q259 q261 q241 :); have q266 := (fun (q242 : 1 + log (Nat.cast q118) ≤ 1) =>
     have q263 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q262 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ q199)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ q243)) q242) :);
     have q264 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q256 q263 :); have q265 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q253 q264 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q265 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q266 :) :); have q269 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q268 q210 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q216 :);
     have q270 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q237 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q269 :);
     have q272 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2))) _ q272 :); have q274 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1
     (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)))) _ q273 :); have q286 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q227 q106 :);
     have q302 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 ((1 + log (Nat.cast q118)) * q2) :); have q303 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1) _ q302 :);
     have q328 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 1) :);
     have q333 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q124 :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7)) _ q333 :); have q338 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) :);
     have q339 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7)) _ q338 :); have q340 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 q124) _ q339 :); have q347 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 ((1 + log (Nat.cast q118)) ^ 2 * q7) :); have q348 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) _ q347 :); have q349 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124) _ q348 :);
     have q353 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) :); have q354 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) _ q353 :); have q355 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124) _ q354 :); have q360 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) _ q347 :); have q361 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124) _ q360 :);
     have q365 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) :); have q366 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) _ q365 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124) _ q366 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) :); have q373 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7)) _ q372 :);
     have q374 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124) _ q373 :); have q378 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) :);
     have q379 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7)) _ q378 :); have q380 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124) _ q379 :); have q391 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (1 + log (Nat.cast q118)) :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q124 :);
     have q401 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q70 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q210 q212) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 1))) :);
     have q402 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (q16 ^ 3) ((1 + log (Nat.cast q118)) ^ 2) :); have q403 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q401 q402 :);
     have q404 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q403 q397 :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q404 q125 :);
     have q406 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q210 q212)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 1))) :); have q407 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q7 ((1 + log (Nat.cast q118)) ^ 2) :);
     have q408 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q406 q407 :); have q417 := (fun (q411 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) (q412 : 0 < (1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) => have q415 := (fun (q413 : (1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 1) =>
     OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) 2) q412 q413) q411 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q415 :) :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 (log (1 + log (Nat.cast q118))) :);
     have q430 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2))) _ q429 :); have q431 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q430 :); have q432 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q431 :);
     have q433 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q432 :);
     have q434 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (1 + log (Nat.cast q118))) q433 :);
     have q435 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)) :); have q436 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118)))) _ q435 :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q436 :); have q438 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q437 :);
     have q439 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q438 :);
     have q441 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 3 (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log q16)
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 122880000 _ _ _ _ q24)) :); have q442 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q29 :);
     have q443 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2))))) _ q442 :); have q447 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2))) _ q446 :); have q448 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q447 :);
     have q449 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q448 :); have q453 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2)))) _ q452 :); have q454 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q453 :); have q455 := (OAI.NumberTheory.HeckeWeil.Money.payScale 122880000 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091182200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q454 :);
     have q456 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q455 (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ q47))) :); have q458 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1)) _ q436 :);
     have q459 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091182200000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q458 :); have q460 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q459 :); have q461 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q29 :); have q462 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091182200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2))))) _ q461 :);
     have q463 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q460 q462 :); have q464 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) :);
     have q465 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q464 :); have q466 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) _ q465 :); have q467 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091182200000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2))))) _ q466 :); have q474 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) _ q473 :);
     have q475 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q474 :); have q476 := (OAI.NumberTheory.HeckeWeil.Money.payScale 509134604 6931
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091182200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091182200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) 1 q475 :); have q479 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) _ q478 :);
     have q480 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q479 :); have q481 := (OAI.NumberTheory.HeckeWeil.Money.payScale 509134604 10000
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091182200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10182528240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q480 :);
     have q485 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) _ q484 :); have q486 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q485 :);
     have q487 := (OAI.NumberTheory.HeckeWeil.Money.payScale 509061157 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091916670000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10182528240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q486 :);
     have q488 := (OAI.NumberTheory.HeckeWeil.Money.payScale 509061157 6932 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091916670000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091916670000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3528811940324 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3528811940324 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3528811940324 _ _ _ _ q472))) :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) _ q491 :);
     have q493 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q492 :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.payScale 30000 19021
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091346040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091916670000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q493 :);
     have q496 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q495 :); have q497 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) _ q496 :); have q498 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091346040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2))))) _ q497 :);
     have q499 := (OAI.NumberTheory.HeckeWeil.Money.payScale 30000 4096 (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091346040000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091346040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q498 :);
     have q503 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q97 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) _ q503 :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091346040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2))))) _ q504 :);
     have q506 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q24 :);
     have q507 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091346040000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2))))) _ q506 :); have q510 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2))) _ q509 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091346040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q510 :);
     have q512 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q511 :);
     have q516 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) _ q515 :); have q517 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q516 :);
     have q518 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091346040000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
     (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q517 :);
     have q520 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2))) _ q519 :); have q521 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3528811940324 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5091427960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q520 :); have q522 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log q16) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q521 :);
     have q523 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q518 q522 :); have q531 := (fun (q418 : log 1 < log (1 + log (Nat.cast q118))) (q419 : log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) = log ((1 + log
     (Nat.cast q118)) ^ 2) + log (q16 ^ 3)) (q420 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log q16) (q421 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q422 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (q423 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q424 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q425 : log 1 = 0) (q426 : log
     (q16 ^ 3) = OAI.NumberTheory.HeckeWeil.Money.scale 3 (log q16)) (q427 : log ((1 + log (Nat.cast q118)) ^ 2) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log (Nat.cast q118)))) =>
     have q440 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q434 q439 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q427) :); have q444 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q441 q443
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q426) :); have q445 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q440 q444 :); have q450 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 40960000 _) q449 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q425) :); have q457 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q456
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ q52)))
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q422) :); have q468 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q463 q467 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q419) :);
     have q469 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q457 q468 :); have q470 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q450 q469 :); have q471 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q445 q470 :);
     have q482 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q476 q481 q424 :); have q489 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q487 q488 q423 :);
     have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q494 q499 q421 :); have q501 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q489 q500 :); have q502 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q482 q501 :);
     have q508 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q505 q507 q420 :); have q513 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q512 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 _ _ _ _ q430))) q418 :); have q529 := (fun (q428 : log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) => have q524 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _ q464))) q523 q428 :);
     have q525 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q513 q524 :); have q526 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q508 q525 :); have q527 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q502 q526 :);
     have q528 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q471 q527 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q528 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q529 :) :);
     have q532 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q286 :); have q534 := (OAI.NumberTheory.HeckeWeil.Money.DB.powLog (1 + log (Nat.cast q118)) 2 :);
     have q535 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q531 q270 q532 q96 q89 q533 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q16 3) q534 :); have q536 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q417 q535 q286 :); have q543 := (fun (q537 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log ((1 + log (Nat.cast q118)) ^ 2 * q7) < log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) (q538 : 0 < (1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) => have q541 := (fun (q539 : (1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7)) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 2) q538 q539) q537 :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q541 :) :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2))) _ q555 :);
     have q557 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q556 :); have q558 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q557 :); have q559 := (OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 3
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log q16) q558 :);
     have q562 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2))) _ q561 :); have q563 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q562 :);
     have q564 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q563 :);
     have q568 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) _ q567 :); have q569 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q568 :); have q570 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q569 :);
     have q573 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q7))) _ q572 :); have q574 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7)) _ q573 :); have q575 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)))) _ q574 :);
     have q576 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q570 q575 :); have q579 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7))) _ q578 :); have q580 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7)) _ q579 :); have q581 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)))) _ q580 :); have q584 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (log
     ((1 + log (Nat.cast q118)) ^ 2)) :); have q585 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) _ q584 :);
     have q586 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q585 :); have q587 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q586 :); have q588 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q587 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ q562)) :); have q589 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) :);
     have q590 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7)) _ q589 :); have q591 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q590 :); have q592 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)))) _ q591 :); have q594 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (log
     ((1 + log (Nat.cast q118)) ^ 2 * q7)) :); have q595 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q594 :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7)) _ q595 :); have q597 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)))) _ q596 :); have q599 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q598 :); have q600 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q599 :); have q601 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)))) _ q600 :); have q602 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q586) q601 :); have q606 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) _ q605 :); have q607 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q606 :); have q608 := (OAI.NumberTheory.HeckeWeil.Money.payScale 160247044 6931
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) 1 q607 :); have q611 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) _ q610 :);
     have q612 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q611 :);
     have q613 := (OAI.NumberTheory.HeckeWeil.Money.payScale 160247044 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3204899920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q612 :);
     have q620 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) _ q619 :); have q621 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q620 :);
     have q622 := (OAI.NumberTheory.HeckeWeil.Money.payScale 160223927 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602660650000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3204899920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q621 :);
     have q623 := (OAI.NumberTheory.HeckeWeil.Money.payScale 160223927 6932 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602660650000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602660650000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _ q604))) :); have q627 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) _ q626 :);
     have q628 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q627 :);
     have q629 := (OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602660650000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q628 :);
     have q631 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7))) _ q630 :); have q632 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7)) _ q631 :); have q633 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)))) _ q632 :); have q634 := (OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q633 :);
     have q638 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7))) _ q637 :); have q639 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7)) _ q638 :); have q640 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)))) _ q639 :); have q643 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2))) _ q642 :); have q644 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q643 :);
     have q645 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q644 :);
     have q649 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q16))) _ q648 :); have q650 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q649 :);
     have q651 := (OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q16))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q650 :);
     have q652 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q651 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q594))) :); have q656 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2))) _ q655 :);
     have q657 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q656 :); have q658 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q7) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q657 :); have q666 := (fun (q544 : log ((1 + log (Nat.cast q118)) ^ 2 * q7) = log ((1 + log (Nat.cast q118)) ^ 2) + log q7) (q545 : log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) = log ((1 + log (Nat.cast q118)) ^ 2) + log (q16 ^ 3)) (q546 : log q7 ≤ log q16) (q547 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log q16)
     (q548 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q549 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (q550 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q551 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q552 : log (q16 ^ 3) = OAI.NumberTheory.HeckeWeil.Money.scale 3
     (log q16)) => have q565 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q559 q564 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q552) :); have q582 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q576 q581
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q549) :); have q583 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q565 q582 :); have q593 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q588 q592
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q545) :); have q603 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q597 q602 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q544) :);
     have q614 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q608 q613 q551 :); have q615 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q603 q614 :); have q616 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q593 q615 :);
     have q617 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q583 q616 :); have q624 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q622 q623 q550 :);
     have q635 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q629 q634 q548 :); have q636 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q624 q635 :);
     have q646 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q640 q645 q547 :); have q659 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ q598))) q658 q546 :); have q664 := (fun (q553 : log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log ((1 + log (Nat.cast q118)) ^ 2 * q7)) =>
     have q653 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q589))) q652 q553 :); have q660 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q653 q659 :); have q661 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q646 q660 :);
     have q662 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q636 q661 :); have q663 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q617 q662 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q663 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q664 :) :);
     have q668 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q666 q229 q532 q667 q96 q89 q533 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q16 3) :); have q669 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q543 q668 q286 :); have q676 := (fun (q670 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log ((1 + log (Nat.cast q118)) * q2) < log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) (q671 : 0 < (1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) => have q674 := (fun (q672 : (1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2)) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 2) q671 q672) q670 :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q674 :) :); have q690 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (1 + log (Nat.cast q118))) :); have q691 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2)) _ q690 :); have q692 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) * q2))) _ q691 :);
     have q693 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log 1))) _ q692 :); have q694 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q693 :); have q695 := (OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (1 + log (Nat.cast q118))) q694 :);
     have q696 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) :); have q697 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16)) _ q696 :); have q698 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q697 :); have q699 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log q2)))) _ q698 :); have q701 := (OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 3 (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log q16) (@OAI.NumberTheory.HeckeWeil.Money.payRight 61440000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 61440000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 61440000 _ _ _ _ q555))) :); have q706 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2))) _ q705 :); have q707 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q706 :);
     have q713 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2))) _ q712 :); have q714 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q713 :); have q715 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q714 :);
     have q716 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q715 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q572))) :); have q718 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (log ((1 + log (Nat.cast q118)) * q2)) :);
     have q719 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2)) _ q718 :);
     have q720 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ q719 :); have q721 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q720 :); have q722 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (log (1 + log (Nat.cast q118))) :); have q723 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2)) _ q722 :); have q724 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2))) _ q723 :);
     have q725 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ q724 :); have q726 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q725 :); have q728 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118)))) _ q727 :);
     have q729 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2))) _ q728 :); have q730 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1))) _ q729 :); have q731 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q730 :);
     have q732 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q726 q731 :); have q734 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) _ q696 :); have q735 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q734 :); have q736 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q2)))) _ q735 :); have q737 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2))) _ q561 :);
     have q738 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q737 :); have q739 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q2)))) _ q738 :); have q740 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q736 q739 :); have q745 := (OAI.NumberTheory.HeckeWeil.Money.payScale 160247044 6931
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _ q604))) :); have q748 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) _ q747 :);
     have q749 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q748 :);
     have q750 := (OAI.NumberTheory.HeckeWeil.Money.payScale 160247044 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602429480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3204899920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q749 :); have q754 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) _ q753 :);
     have q755 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q754 :);
     have q756 := (OAI.NumberTheory.HeckeWeil.Money.payScale 160223927 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602660650000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3204899920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q755 :); have q757 := (OAI.NumberTheory.HeckeWeil.Money.payScale 160223927 6932
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602660650000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602660650000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1110672261964 _ _ _ _ q604))) :); have q761 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) _ q760 :);
     have q762 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q761 :);
     have q763 := (OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602660650000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q762 :); have q764 := (OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q630))) :);
     have q768 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q637 :); have q769 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q16))) _ q768 :);
     have q770 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2)))) _ q769 :);
     have q771 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q643 :);
     have q772 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q2)))) _ q771 :);
     have q777 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2))) _ q776 :); have q778 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q777 :); have q779 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log (1 + log (Nat.cast q118))) :);
     have q780 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2)) _ q779 :); have q781 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0
     (log ((1 + log (Nat.cast q118)) * q2))) _ q780 :); have q782 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log 1))) _ q781 :); have q783 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000
     (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q782 :); have q787 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2))) _ q786 :);
     have q788 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log
     (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q787 :);
     have q789 := (OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602470440000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 1110672261964 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1602511400000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) * q2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log q2))) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (q16 ^ 3)) + OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (log q16)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q788 :); have q790 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q789
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q718))) :); have q798 := (fun (q677 : log 1 < log
     (1 + log (Nat.cast q118))) (q678 : log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) = log ((1 + log (Nat.cast q118)) ^ 2) + log (q16 ^ 3)) (q679 : log ((1 + log (Nat.cast q118)) * q2) = log (1 + log (Nat.cast q118)) + log q2)
     (q680 : log q2 ≤ log q16) (q681 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log q16) (q682 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q683 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     (q684 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q685 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q686 : log 1 = 0) (q687 : log
     (q16 ^ 3) = OAI.NumberTheory.HeckeWeil.Money.scale 3 (log q16)) (q688 : log ((1 + log (Nat.cast q118)) ^ 2) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log (Nat.cast q118)))) =>
     have q700 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q695 q699 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q688) :); have q702 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q701
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ q561)))
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q687) :); have q708 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 20480000 _) q707 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q686) :);
     have q709 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q702 q708 :); have q710 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q700 q709 :); have q717 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q716
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q578)))
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q683) :); have q733 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q721 q732 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q679) :);
     have q741 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q740 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q589))) (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q678) :); have q742 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q733 q741 :);
     have q743 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q717 q742 :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q710 q743 :); have q751 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q745 q750 q685 :);
     have q758 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q756 q757 q684 :); have q765 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q763 q764 q682 :);
     have q766 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q758 q765 :); have q767 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q751 q766 :); have q773 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q770 q772 q681 :);
     have q774 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q773 (@OAI.NumberTheory.HeckeWeil.Money.payLe 20480000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ q729)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q656)) q680) :);
     have q784 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q778 q783 q677 :); have q796 := (fun (q689 : log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log ((1 + log (Nat.cast q118)) * q2)) => have q791 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _ q589))) q790 q689 :); have q792 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q784 q791 :);
     have q793 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q774 q792 :); have q794 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q767 q793 :); have q795 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q744 q794 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q795 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q796 :) :); have q799 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q217 q5 :);
     have q800 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q799 :);
     have q802 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q798 q270 q532 q800 q801 q96 q89 q533 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q16 3) q534 :); have q803 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q676 q802 q286 :); have q811 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q7 * (1 + log (Nat.cast q118))))) _ q223 :); have q812 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3))) _ q811 :); have q834 := (fun (q128 : Amb)
     (q129 : ∃ (x : NumberField ↥q128), F ≤ q128 ∧ Action.Defined q120.toAction q128 0 ∧ log (Nat.cast (finrank ℚ ↥q128)) ≤ q7 * (1 + log (Nat.cast q118)) ∧ adelicCost ↥q128 ≤ q7 * (1 + log (Nat.cast q118)) ^ 2) =>
     have q143 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) _ q142 :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q143 :); have q145 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q7 * (1 + log
     (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q7))))) _ q144 :); have q146 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log
     (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     ((1 + log (Nat.cast q118)) ^ 2 * q7)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q7 * (1 + log
     (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)))))) (log (1 + log (Nat.cast q118))) q145 :);
     have q150 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128)))))) _ q149 :);
     have q151 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q146 q150 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog _ 2)) :);
     have q154 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) _ q153 :);
     have q155 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7))))) _ q154 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q155 q156 :);
     have q158 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q151 q157 :); have q162 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log
     (Nat.cast (finrank ℚ ↥q128)))))) _ q161 :); have q167 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log
     (Nat.cast (finrank ℚ ↥q128)))))) _ q166 :); have q169 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) _ q168 :);
     have q170 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) _ q169 :);
     have q171 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7))))) _ q170 :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q167 q171 :); have q221 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q162 q172 q220 :);
     have q226 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128)))))) _ q225 :);
     have q230 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q148))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q166)) q226 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q229) :); have q231 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q221 q230 :);
     have q232 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q231 :); have q234 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) _ q233 :);
     have q235 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q234 :);
     have q236 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7))))) _ q235 :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q153)) q236 q270 :);
     have q275 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1
     (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128)))))) _ q274 :);
     have q278 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) _ q277 :);
     have q279 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7))))) _ q278 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log
     (Nat.cast (finrank ℚ ↥q128))))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log
     (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q279 :);
     have q281 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (log (Nat.cast (finrank ℚ ↥q128)))) :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log
     (Nat.cast q118)))) _ q281 :); have q283 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1
     (log 1)) _ q282 :); have q284 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7))))) _ q283 :); have q285 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q280 q284 :); have q297 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128))) :); have q306 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 (log (Nat.cast (finrank ℚ ↥q128))) :); have q392 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (log (Nat.cast (finrank ℚ ↥q128))) :);
     have q393 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q391 q392 :); have q810 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log
     (Nat.cast (finrank ℚ ↥q128))))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q7 * (1 + log (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2 * q7)))))) (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
     (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast (finrank ℚ ↥q128))))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log
     (Nat.cast q118)) ^ 2)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q7 * (1 + log
     (Nat.cast q118)))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log ((1 + log (Nat.cast q118)) ^ 2 * q7)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ q278) :); have q813 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (1 + log (Nat.cast q118))) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log
     (Nat.cast (finrank ℚ ↥q128)))))) _ q812 :); have q814 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q810 q813 :); have q815 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q814
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q273)) q668 :); have q832 := (fun (q130 : NumberField ↥q128) (q131 : F ≤ q128 ∧ Action.Defined q120.toAction q128 0 ∧ log
     (Nat.cast (finrank ℚ ↥q128)) ≤ q7 * (1 + log (Nat.cast q118)) ∧ adelicCost ↥q128 ≤ q7 * (1 + log (Nat.cast q118)) ^ 2) => have q298 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4
     (adelicCost ↥q128)) _ q297 :); have q299 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (Nat.cast (finrank ℚ ↥q128)))) _ q298 :);
     have q300 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2)) _ q299 :);
     have q301 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7)))) _ q300 :); have q304 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (Nat.cast (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128))) _ q303 :);
     have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7)))) _ q304 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128)) _ q306 :); have q308 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2)) _ q307 :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log
     (Nat.cast q118)) ^ 2 * q7)))) _ q308 :); have q310 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q305 q309 :); have q312 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128)) + adelicCost ↥q128) :); have q313 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q312 :); have q314 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7))) _ q313 :); have q315 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast
     (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128)))) _ q314 :);
     have q316 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 (adelicCost ↥q128) :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128)))) _ q316 :); have q318 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast (finrank ℚ ↥q128)))) _ q317 :);
     have q319 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2)) _ q318 :);
     have q320 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7)))) _ q319 :); have q321 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ _ q298))) q320 :);
     have q324 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) :); have q325 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128)) _ q324 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7))) _ q325 :);
     have q327 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log
     (Nat.cast (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 8 (adelicCost ↥q128)))) _ q326 :);
     have q329 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 8 (adelicCost ↥q128))) _ q328 :); have q330 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log
     (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 0 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log
     (Nat.cast q118)) ^ 2 * q7)))) _ q329 :); have q331 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ q312))) q330 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 0 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q334 :);
     have q336 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log
     (Nat.cast (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 8 (adelicCost ↥q128)))) _ q335 :);
     have q341 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q340 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast
     (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 8 (adelicCost ↥q128)))) _ q341 :);
     have q350 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q349 :); have q351 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast
     (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128)))) _ q350 :);
     have q356 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q355 :); have q357 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast
     (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128)))) _ q356 :);
     have q362 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q361 :); have q363 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast
     (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128)))) _ q362 :);
     have q364 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log
     (Nat.cast (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     (adelicCost ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log
     (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) ^ 2 * q7))))) (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast
     (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     (adelicCost ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log
     (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 8
     ((1 + log (Nat.cast q118)) ^ 2 * q7))))) ((1 + log (Nat.cast q118)) ^ 2 * q7) q363 :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log
     (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q367 :);
     have q369 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log
     (Nat.cast (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128)))) _ q368 :);
     have q371 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (Nat.cast (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     (adelicCost ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log
     (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) ^ 2 * q7))))) (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 8 (log (Nat.cast
     (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     (adelicCost ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log
     (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 ((1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) ^ 2 * q7))))) (log (Nat.cast (finrank ℚ ↥q128))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ q306))) :); have q375 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q374 :);
     have q376 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (Nat.cast (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128)))) _ q375 :);
     have q381 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) + OAI.NumberTheory.HeckeWeil.Money.scale 4
     ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1)) _ q380 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (Nat.cast
     (finrank ℚ ↥q128))) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) + OAI.NumberTheory.HeckeWeil.Money.scale 4 (adelicCost ↥q128)))) _ q381 :); have q390 := (fun
     (q287 : (1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) = (1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128))) (q288 : (1 + log (Nat.cast q118)) * q2 + log (Nat.cast
     (finrank ℚ ↥q128)) + adelicCost ↥q128 = (1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128) (q289 : (1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1 = (1 + log
     (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) (q290 : q124 < (1 + log (Nat.cast q118)) * q2 + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) (q291 : (1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3 ≤ q124) (q292 : adelicCost ↥q128 ≤ (1 + log (Nat.cast q118)) ^ 2 * q7) (q293 : OAI.NumberTheory.HeckeWeil.Money.scale 4 1 < (1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3)
     (q294 : OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) ^ 2 * q7) < (1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) (q295 : OAI.NumberTheory.HeckeWeil.Money.scale 4 ((1 + log (Nat.cast q118)) * q2) < (1 + log
     (Nat.cast q118)) ^ 2 * q16 ^ 3) => have q311 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q301 q310 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q287) :);
     have q322 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q321 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q288) :); have q323 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q311 q322 :);
     have q332 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q327 q331 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q289) :); have q337 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q336
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ _ q324))) q290 :);
     have q343 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q342 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ q124
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ q124 q333))) q291 :); have q344 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q337 q343 :); have q345 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q332 q344 :);
     have q346 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q323 q345 :); have q352 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ _ q318)) q351 q292 :); have q358 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ q328))) q357 q293 :); have q359 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q352 q358 :);
     have q370 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q364 q369 q294 :); have q383 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _ q303))) q382 q295 :); have q388 := (fun (q296 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (Nat.cast
     (finrank ℚ ↥q128))) < (1 + log (Nat.cast q118)) ^ 2 * q16 ^ 3) => have q377 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q371 q376 q296 :); have q384 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q377 q383 :);
     have q385 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q370 q384 :); have q386 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q359 q385 :); have q387 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q346 q386 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q387 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q388 :) :); have q394 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (adelicCost ↥q128) :);
     have q395 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q393 q394 :); have q396 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q395 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) :);
     have q398 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q396 q397 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q394 q408 :); have q830 := (fun (q132 : F ≤ q128)
     (q133 : Action.Defined q120.toAction q128 0 ∧ log (Nat.cast (finrank ℚ ↥q128)) ≤ q7 * (1 + log (Nat.cast q118)) ∧ adelicCost ↥q128 ≤ q7 * (1 + log (Nat.cast q118)) ^ 2) => have q828 := (fun (q134 : Action.Defined q120.toAction q128 0)
     (q135 : log (Nat.cast (finrank ℚ ↥q128)) ≤ q7 * (1 + log (Nat.cast q118)) ∧ adelicCost ↥q128 ≤ q7 * (1 + log (Nat.cast q118)) ^ 2) => have q826 := (fun (q136 : log (Nat.cast (finrank ℚ ↥q128)) ≤ q7 * (1 + log (Nat.cast q118)))
     (q137 : adelicCost ↥q128 ≤ q7 * (1 + log (Nat.cast q118)) ^ 2) => have q410 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q409 q137 :); have q819 := (fun (q141 : ¬q2 * (1 + log (Nat.cast q118)) + log (Nat.cast
     (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1 ≤ q124) => have q399 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q398 q141 :); have q400 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q399 :);
     have q804 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q390 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) q400 q405 q410 q536 q669 q803 :); have q805 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (Nat.cast (finrank ℚ ↥q128)))) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 2) q286 q804 :);
     have q806 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q275 q285 q805 :); have q807 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q271 q806 :); have q808 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 2) q286 q804) q136 :); have q809 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q284 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q159))) q808 :); have q816 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q809 q815 :);
     have q817 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q807 q816 :); have q818 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q232 q817 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q818 :) :);
     have q823 := (fun ⦃q138 : X.pts → ℂ⦄ (q139 : q138 ∈ {f | AV.SmallSec X q118 1 (Action.actAll q120.toAction) F (q2 * (1 + log (Nat.cast q118)) + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) f}) => have q821 := (fun
     (q140 : AV.SmallSec X q118 1 (Action.actAll q120.toAction) F (q2 * (1 + log (Nat.cast q118)) + log (Nat.cast (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) q138) => AV.SmallSec.mono
     (@AV.SmallSec.mono_field X q118 _ _ F q122 _ q138 q140 q123) (Classical.byContradiction q819) :); (@id
     (q138 ∈ {f | AV.SmallSec X q118 1 (Action.actAll q120.toAction) F (q2 * (1 + log (Nat.cast q118)) + log (Nat.cast
                (finrank ℚ ↥q128)) + adelicCost ↥q128 + 1) f} → q138 ∈ {b | AV.SmallSec X q118 1 (Action.actAll q120.toAction) q122 q124 b}) q821 q139 :) :); have q824 := (@Submodule.span_mono ℂ _ Complex.instSemiring _
     (Pi.Function.module X.pts ℂ ℂ) _ _ q823 :); (LE.le.trans (Eq.ge (@q6 _ q119 _ q121 _ q130 q132 q134)) q824 :) :); (@And.casesOn _ _ (fun x =>
     AV.sec X q118 1 ≤ Submodule.span ℂ {b | AV.SmallSec X q118 1 (Action.actAll q120.toAction) q122 q124 b}) q135 q826 :) :); (@And.casesOn _ _ (fun x =>
     AV.sec X q118 1 ≤ Submodule.span ℂ {b | AV.SmallSec X q118 1 (Action.actAll q120.toAction) q122 q124 b}) q133 q828 :) :); (@And.casesOn _ _ (fun x =>
     AV.sec X q118 1 ≤ Submodule.span ℂ {b | AV.SmallSec X q118 1 (Action.actAll q120.toAction) q122 q124 b}) q131 q830 :) :); (@Exists.casesOn _ _ (fun x =>
     AV.sec X q118 1 ≤ Submodule.span ℂ {b | AV.SmallSec X q118 1 (Action.actAll q120.toAction) q122 q124 b}) q129 q832 :) :); (@Exists.casesOn _ _ (fun x =>
     AV.sec X q118 1 ≤ Submodule.span ℂ {b | AV.SmallSec X q118 1 (Action.actAll q120.toAction) q122 q124 b}) (q10 _ q127 _ q121) q834 :) :); (@Exists.intro ℝ (fun C => 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (T : Twist
     (AV.auto X d)), Twist.Killed T m → ∀ (V : Amb), F ≤ V → ∀ (H : ℝ), C * (1 + log (Nat.cast m)) ^ 2 ≤ H → AV.sec X m 1 ≤ Submodule.span ℂ {b | AV.SmallSec X m 1 (Action.actAll T.toAction) V H b}) (q16 ^ 3) (And.intro
     (Classical.byContradiction q117) q836) :) :); (@And.casesOn _ _ (fun x => ∃ C, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (T : Twist (AV.auto X d)), Twist.Killed T m → ∀ (V : Amb), F ≤ V → ∀ (H : ℝ), C * (1 + log
     (Nat.cast m)) ^ 2 ≤ H → AV.sec X m 1 ≤ Submodule.span ℂ {b | AV.SmallSec X m 1 (Action.actAll T.toAction) V H b}) q19 q838 :) :); (@And.casesOn _ _ (fun x => ∃ C, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (T : Twist
     (AV.auto X d)), Twist.Killed T m → ∀ (V : Amb), F ≤ V → ∀ (H : ℝ), C * (1 + log (Nat.cast m)) ^ 2 ≤ H → AV.sec X m 1 ≤ Submodule.span ℂ {b | AV.SmallSec X m 1 (Action.actAll T.toAction) V H b}) q17 q840 :) :); (@Exists.casesOn _ _
     (fun x => ∃ C, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (T : Twist (AV.auto X d)), Twist.Killed T m → ∀ (V : Amb), F ≤ V → ∀ (H : ℝ), C * (1 + log
     (Nat.cast m)) ^ 2 ≤ H → AV.sec X m 1 ≤ Submodule.span ℂ {b | AV.SmallSec X m 1 (Action.actAll T.toAction) V H b}) (@Eventually.exists _ _ _ q12 q15) q842 :) :); (@And.casesOn _ _ (fun x => ∃ C, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (T : Twist
     (AV.auto X d)), Twist.Killed T m → ∀ (V : Amb), F ≤ V → ∀ (H : ℝ), C * (1 + log (Nat.cast m)) ^ 2 ≤ H → AV.sec X m 1 ≤ Submodule.span ℂ {b | AV.SmallSec X m 1 (Action.actAll T.toAction) V H b}) q8 q844 :) :); (@Exists.casesOn _ _
     (fun x => ∃ C, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (T : Twist (AV.auto X d)), Twist.Killed T m → ∀ (V : Amb), F ≤ V → ∀ (H : ℝ), C * (1 + log
     (Nat.cast m)) ^ 2 ≤ H → AV.sec X m 1 ≤ Submodule.span ℂ {b | AV.SmallSec X m 1 (Action.actAll T.toAction) V H b}) (@Twist.split qi1 _ qi4 _ qi6 d qi2) q846 :) :);
     (@And.casesOn _ _ (fun x => ∃ C, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (T : Twist (AV.auto X d)), Twist.Killed T m → ∀ (V : Amb), F ≤ V → ∀ (H : ℝ), C * (1 + log
        (Nat.cast m)) ^ 2 ≤ H → AV.sec X m 1 ≤ Submodule.span ℂ {b | AV.SmallSec X m 1 (Action.actAll T.toAction) V H b}) q3 q848 :)
   exact @Exists.casesOn _ _ (fun x => ∃ C, 1 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (T : Twist (AV.auto X d)), Twist.Killed T m → ∀ (V : Amb), F ≤ V → ∀ (H : ℝ), C * (1 + log
     (Nat.cast m)) ^ 2 ≤ H → AV.sec X m 1 ≤ Submodule.span ℂ {b | AV.SmallSec X m 1 (Action.actAll T.toAction) V H b}) q1 q850)

variable [Trap.Theory]

set_option maxHeartbeats 4000000 in
/-- Choose coefficient field `V` and global equations cutting transversely.
We retain control of local differents at representative pads, for each
point of the cut. -/
private theorem cut (S : Finset Nat.Primes) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Nat.Primes) (m : ℕ), p.val ≤ m →
      ∀ (T : Twist (X.auto d)), T.Killed m →
      let H := C * (1 + log m)^2
      ∃ (V : Amb) (_ : NumberField V), F ≤ V ∧ adelicCost V ≤ H ∧
        X.sec m 1 ≤ Submodule.span ℂ {b | X.SmallSec m 1 T.actAll V H b} ∧
        ∃ f : Fin X.g → X → ℂ,
          (∀ i, X.SmallSec m 1 T.actAll V H (f i)) ∧
          X.Transverse (m ^ 2 * 1) (fun i => X.geo m 1 (f i)) ∧
          ∀ q ∈ insert p S, ∀ e : Pad q, IsRep V e →
            ∀ u ∈ zeros f, T.Smooth u → ∀ [NumberField (T.field V u)],
              localDiff (T.field V u) e ≤ C := by
  obtain ⟨a,r,trap⟩ := Trap.Theory.trap X d
  obtain ⟨E,hE,prep⟩ := prepField F S a r
  obtain ⟨J,hJ,span⟩ := small_span X F d
  obtain ⟨B,hB,ha,hE',hJ',hcard⟩ := ((eventually_ge_atTop (100 : ℝ)).and
    ((eventually_ge_atTop (a : ℝ)).and
      ((eventually_ge_atTop E).and
        ((eventually_ge_atTop J).and
          (eventually_ge_atTop (Fintype.card X.ι : ℝ)))))).exists
  refine ⟨B^8, by (set_option backward.isDefEq.respectTransparency false in
                   have q2 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log B)
                   let q3 := OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (B ^ 8))
                   have q4 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q3 _ q2
                   have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q4
                   have q6 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log 1))) _ q5
                   let q7 := q3 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                   have q8 := OAI.NumberTheory.HeckeWeil.Money.payScale 5120000 8 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log 1)) + (q3 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
                     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
                     (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5120000
                     (log 1)) + q7) (log B) q6
                   have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5120000 5120000 (log (B ^ 8))
                   have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q9
                   have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q10
                   have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log 1))) _ q11
                   have q13 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
                   have q14 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q8 q12 q13
                   have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5120000 (log 1)
                   have q16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q15
                   have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q16
                   let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 (log (B ^ 8)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
                   have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q17
                   have q20 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ log_one
                   have q21 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.payZero 5120000 _) q20
                   have q22 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q14 q21
                   have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886323240000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                   have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q23
                   have q25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q24
                   let q26 := q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                   have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q25
                   have q28 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q26)
                     (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                     (log 1)) + q26) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q27
                   have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                   have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q29
                   have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q30
                   have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q31
                   have q33 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q28 q32
                   have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                   have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q34
                   have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q35
                   have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q36
                   have q38 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q37 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
                   let q39 := q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                   let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                     (log 1)) + q39
                   have q41 := OAI.NumberTheory.HeckeWeil.Money.payScale 188640516 6931 q40 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q39) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _
                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1307467416396 _)))
                   have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886323240000 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                   have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q42
                   have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q43
                   have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q44
                   let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3772728400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                     (log 1)) + q39
                   have q47 := OAI.NumberTheory.HeckeWeil.Money.payScale 188640516 10000 q40 q46 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q45
                   have q48 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q41 q47 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                   have q49 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q38 q48
                   have q50 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q22 q49
                   have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886595370000 1886133030000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                   have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q51
                   have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q52
                   have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q53
                   let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886595370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                     (log 1)) + q39
                   have q56 := OAI.NumberTheory.HeckeWeil.Money.payScale 188613303 10000 q55 q46 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q54
                   let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886595370000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q39
                   have q58 := OAI.NumberTheory.HeckeWeil.Money.payScale 188613303 6932 q55 q57 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ q39 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _
                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1307467416396 _)))
                   have q59 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q56 q58 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                   have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886405160000 190210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                   have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q60
                   have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q61
                   have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q62
                   let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q39
                   have q65 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q64 q57 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q63
                   have q66 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q64 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q39 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q18 _
                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q29)))
                   have q67 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                   have q68 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q66 q67
                   have q69 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q59 q68
                   have q70 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
                   have q71 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                   have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q71 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
                   have q73 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q72 hB
                   have q74 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q70 q73
                   have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q34
                   have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q75
                   have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q76
                   have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10240000 (log (B ^ 8))) _ q2
                   have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q78
                   have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q79
                   have q81 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q80 q74
                   have q82 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q70 q73
                   have q83 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 8 q82
                   have q84 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 8
                   have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                   have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q85
                   have q87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 7
                   have q88 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q86 q87
                   have q89 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q84 q88
                   have q90 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q89
                   have q98 := fun (q1 : ¬1 ≤ B ^ 8) => have q91 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q90 q1 :); have q92 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q91 :);
                     have q93 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q83 q92 :); have q94 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5120000 q7 _ _ _
                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5120000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5120000 q3 _ _ _ q9))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5120000 _ _ q7 _ q17) q93 :);
                     have q95 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q81 q94 :); have q96 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q69 q95 :); have q97 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q50 q96 :);
                     (OAI.NumberTheory.HeckeWeil.Money.crash _ q97 :)
                   exact Classical.byContradiction q98), ?_⟩
  intro p m hpm T hT H
  have hm := p.property.two_le.trans hpm
  obtain ⟨V,_,hFV,hcost,hsum,hlocal⟩ := prep p m hpm
  have sp := span m hm T hT V hFV
  -- Local targets
  have ex : ∀ q ∈ insert p S, ∀ e : Pad q, ∃ t, Trap.Target X T m V e r a t :=
    fun q hq => trap m hm T hT V hFV q (hlocal q hq).1
  choose! t ht using ex
  -- Approximation by global sections
  choose f small close using fun i : Fin X.g =>
    T.secCRT hFV hT (sp _ le_rfl) (insert p S) (fun _ => r)
      (fun q e => t q e i) (fun q hq e _ => (ht q hq e).sections i)
  -- These hit the traps, giving both transversality and the local bound
  have hit := fun q hq (e : Pad q) (he : IsRep V e) =>
    (ht q hq e).robust f (fun i => (small i).mem) (fun i => (small i).cov)
      (fun i => close i q hq e he)
  refine ⟨V,inferInstance,hFV,by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  have q2 := @inferInstance _ qi1
                                  let q3 := adelicCost ↥V
                                  have q4 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 327680000 (log B)
                                  let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (B ^ 8))
                                  have q6 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q5 _ q4
                                  let q7 := 1 + log (Nat.cast m)
                                  let q8 := q7 ^ 2
                                  let q9 := log q8
                                  let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q9
                                  have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q6
                                  have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q11
                                  let q13 := q8 * B ^ 8
                                  let q14 := log q13
                                  let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q14
                                  let q16 := E * q8
                                  let q17 := log q16
                                  let q18 := q15 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q17
                                  let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)
                                  let q20 := q18 + (q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
                                  have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q20 _ q12
                                  let q22 := q5 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
                                  let q23 := q10 + q22
                                  let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q23
                                  have q25 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 8 (q24 + q20) (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q10 + (q5 + OAI.NumberTheory.HeckeWeil.Money.scale 327680000 (log B))) + q20) (log B) q21
                                  have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (B ^ 8))
                                  have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q26
                                  have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q27
                                  have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q28
                                  have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q20 _ q29
                                  have q31 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
                                  have q32 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q25 q30 q31
                                  have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13204262680000 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                  have q34 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1) _ q33
                                  let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (B ^ 8)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
                                  let q36 := q10 + q35
                                  have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q34
                                  let q38 := q18 + (q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
                                  have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q37
                                  let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q36
                                  let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q36
                                  have q42 := OAI.NumberTheory.HeckeWeil.Money.payScale 286720000 2 (q40 + q38) (q41 + q38) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q39
                                  have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                                  have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q43
                                  have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q44
                                  have q46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q45
                                  have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q46
                                  have q48 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q42 q47
                                  have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                  have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q49
                                  have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q50
                                  have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q51
                                  have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q52
                                  have q54 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q53 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
                                  have q55 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q32 q54
                                  have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _
                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q15 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q17))
                                  have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q56
                                  have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log E)
                                  have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q58
                                  let q60 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
                                  let q61 := q15 + q60
                                  have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q61 _ q59
                                  have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q62
                                  have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q9
                                  have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q10 (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q9) q35 q9 q64
                                  have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q65
                                  let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)
                                  let q68 := q67 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                                  let q69 := q61 + q68
                                  have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q66
                                  have q71 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q63 q70
                                  have q72 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q7 1) (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN B 4)
                                  have q73 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 8
                                  have q74 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                  have q75 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q74
                                  have q76 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 7
                                  have q77 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q75 q76
                                  have q78 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q73 q77
                                  have q79 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q7 2
                                  have q80 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q79 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _
                                    (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q7 1))
                                  have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q78 q80
                                  have q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (B ^ 8) q8
                                  have q83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q81 q82
                                  have q84 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q83
                                  have q88 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ q3 q16 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                                    (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ E E _ q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr E) q80)) hcost
                                  have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q64
                                  have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q93
                                  have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q94
                                  have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q9) _ q27
                                  have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q96
                                  have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q97
                                  have q99 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q95 q98
                                  let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q23
                                  have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q61 _ q68 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q15 _ q60 q14
                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q14)))
                                  have q109 := fun (q102 : 0 < q16) (q103 : 0 ≤ E) => have q107 := (fun (q104 : q8 ≤ 0) => have q105 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q103 q104 :);
                                    (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q105 q102 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q107 :)
                                  have q110 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                                  have q111 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q110 hE
                                  have q113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
                                  have q114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                                  have q115 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q114 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
                                  have q116 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q115 hB
                                  have q117 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q113 q116
                                  have q118 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 8 q117
                                  have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9152271914772 1
                                  have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q122
                                  have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q123
                                  let q125 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q14 + q60
                                  let q126 := q125 + q68
                                  have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q124
                                  let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q23 + q126
                                  have q129 := OAI.NumberTheory.HeckeWeil.Money.payScale 1320483612 6931 q128 (q100 + q126) 1 q127
                                  have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13204262680000 13204836120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                  have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q130
                                  have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q131
                                  have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q132
                                  let q134 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 26409098800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q23 + q126
                                  have q135 := OAI.NumberTheory.HeckeWeil.Money.payScale 1320483612 10000 q128 q134 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q133
                                  have q136 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q129 q135 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                                  have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13206167590000 13202931210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                  have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q140
                                  have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q141
                                  have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q142
                                  let q144 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13206167590000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q23 + q126
                                  have q145 := OAI.NumberTheory.HeckeWeil.Money.payScale 1320293121 10000 q144 q134 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q143
                                  let q146 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13206167590000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q23 + q126
                                  have q147 := OAI.NumberTheory.HeckeWeil.Money.payScale 1320293121 6932 q144 q146 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9152271914772 _ _ q126 _
                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9152271914772 _ _ q23 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9152271914772 _ _ _ _ q122)))
                                  have q148 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q145 q147 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                  have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13204836120000 1331470000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                  have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1) _ q149
                                  have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q150
                                  have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q151
                                  let q153 := q24 + q126
                                  have q154 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 19021 q153 q146 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q152
                                  have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q68 _ q125 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ q67 _
                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ _ _ q43)))
                                  have q156 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 4096 q153 (q24 + (q125 + (q67 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q155
                                  have q157 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                  have q158 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q154 q156 q157
                                  have q159 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q148 q158
                                  have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q49
                                  have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q160
                                  have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q161
                                  have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q162
                                  have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 (log B)
                                  have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q5 _ q164
                                  have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q165
                                  have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q166
                                  let q168 := q67 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                                  have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q125 + q168) _ q167
                                  have q170 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q113 q116
                                  have q171 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q169 q170
                                  have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q15 _ q60 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q14))
                                  let q173 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q10 + (q5 + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log B)))
                                  have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 (q61 + q168) (q125 + q168) q173 q14 q172
                                  have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q60 _ q15 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q17))
                                  have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 (q61 + q168) (q18 + q168) q173 q17 q175
                                  have q177 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q13
                                  have q178 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q16
                                  let q182 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q16
                                  have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q182 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q13)
                                  have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q183
                                  have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q13 + q182) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
                                  have q193 := fun (q179 : q13 < q3) (q180 : q3 ≤ q16) => have q186 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q184 q185 q179 :);
                                    have q187 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q185 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q182 _ _ q16
                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q16))) q180 :); have q191 := (fun (q181 : q16 < q13) => have q188 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q182 _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q16))) q184 q181 :);
                                    have q189 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q187 q188 :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q186 q189 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q190 :) :);
                                    (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q191 :)
                                  have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 40960000 (log B)
                                  have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q5 _ q197
                                  have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q198
                                  have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q199
                                  have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q20 _ q200
                                  have q202 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hE
                                  have q203 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q202 hE'
                                  have q204 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q20 _ q173 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q168 q18 _
                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q19 q67 _ _ q58))) q201 q203
                                  have q209 := fun (q1 : ¬q3 ≤ H) => have q85 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q84 q1 :); have q86 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q85 :);
                                    have q87 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q72 q86 :); have q89 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q87 q88 :);
                                    have q90 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q89 :); have q91 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q90 :);
                                    have q92 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q57 q71 q91 :); have q112 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q109 q89 q111 :);
                                    have q119 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q112 q118 :); have q120 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q119 :);
                                    have q121 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q99 q101 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q120) :); have q137 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q121 q136 :);
                                    have q138 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q92 q137 :); have q139 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q55 q138 :);
                                    have q194 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q193 q86 q88 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q177 _ _ _ q178 q119 q194 :);
                                    have q196 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q174 q176 q195 :); have q205 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q196 q204 :);
                                    have q206 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q171 q205 :); have q207 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q159 q206 :);
                                    have q208 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q139 q207 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q208 :)
                                  exact Classical.byContradiction q209),
    sp H (by (set_option backward.isDefEq.respectTransparency false in
              let q2 := 1 + log (Nat.cast m)
              have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 327680000 (log B)
              let q4 := q2 ^ 2
              let q5 := log q4
              let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q5
              have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q6 _ q3
              let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (B ^ 8))
              have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q7
              have q10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q9
              let q11 := log (B ^ 8 * q4)
              let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q11
              let q13 := q4 * J
              let q14 := log q13
              let q15 := q12 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q14
              let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J)
              let q17 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
              let q18 := q15 + q17
              have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q10
              let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + q6
              let q21 := q8 + q20
              let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21
              let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q8 + (OAI.NumberTheory.HeckeWeil.Money.scale 327680000 (log B) + q6))
              have q24 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 8 (q22 + q18) (q23 + q18) (log B) q19
              have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (B ^ 8))
              have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q20 _ q25
              have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q26
              have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q27
              have q29 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
              have q30 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q24 q28 q29
              have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13204262680000 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
              have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1) _ q31
              let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (B ^ 8))
              let q34 := q33 + q20
              have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ q32
              let q36 := q15 + (q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
              have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q35
              let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q34
              let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q34
              have q40 := OAI.NumberTheory.HeckeWeil.Money.payScale 286720000 2 (q38 + q36) (q39 + q36) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q37
              have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
              have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q41
              have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q42
              have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q43
              have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q44
              have q46 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q40 q45
              have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
              have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q47
              have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q48
              have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q49
              have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q50
              have q52 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q46 q51 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
              have q53 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q30 q52
              let q54 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
              have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q54 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q12 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q14))
              have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q55
              have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q5
              have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q6 (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q5) (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) q5 q57
              have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q58
              have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q59
              let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14
              let q62 := q12 + q61
              have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q62 + q54) _ q60
              have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log J)
              have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q64
              have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q62 _ q65
              have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q5))) _ q66
              have q68 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q63 q67
              have q69 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN B 4) (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q2 1)
              have q70 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 2
              have q71 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q70 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _
                (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 1))
              have q72 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr J) q71
              have q73 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm J q4
              have q74 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q72 q73
              have q75 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 8
              have q76 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
              have q77 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q76
              have q78 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 7
              have q79 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q77 q78
              have q80 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q75 q79
              have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q80 q71
              have q82 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q74 q81
              let q89 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log J)
              let q90 := q89 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
              have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q12 _ q61 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q11))
              let q92 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21
              have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q91
              have q94 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
              have q95 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
              have q96 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q95 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
              have q97 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q96 hB
              have q98 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q94 q97
              have q99 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 8 q98
              have q107 := fun (q100 : 0 < q13) (q101 : 0 ≤ J) => have q105 := (fun (q102 : q4 ≤ 0) => have q103 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q102 q101 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q103 q100 :) :);
                (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q105 :)
              have q115 := fun (q108 : 0 < q13) (q109 : 0 ≤ q4) => have q113 := (fun (q110 : J ≤ 0) => have q111 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q109 q110 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q111 q108 :) :);
                (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q113 :)
              have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9152271914772 1
              have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q121
              have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q122
              let q124 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q11 + q61
              let q125 := q124 + q90
              have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q123
              let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204262680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21 + q125
              have q128 := OAI.NumberTheory.HeckeWeil.Money.payScale 1320483612 6931 q127 (q92 + q125) 1 q126
              have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13204262680000 13204836120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
              have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q129
              have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q130
              have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q131
              let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 26409098800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21 + q125
              have q134 := OAI.NumberTheory.HeckeWeil.Money.payScale 1320483612 10000 q127 q133 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q132
              have q135 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q128 q134 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
              have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13206167590000 13202931210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
              have q140 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q139
              have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q140
              have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q141
              let q143 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13206167590000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21 + q125
              have q144 := OAI.NumberTheory.HeckeWeil.Money.payScale 1320293121 10000 q143 q133 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q142
              let q145 := OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13206167590000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q21 + q125
              have q146 := OAI.NumberTheory.HeckeWeil.Money.payScale 1320293121 6932 q143 q145 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9152271914772 _ _ q125 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9152271914772 _ _ q21 _
                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9152271914772 _ _ _ _ q121)))
              have q147 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q144 q146 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
              have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13204836120000 1331470000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
              have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1) _ q148
              have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q149
              have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q150
              let q152 := q22 + q125
              have q153 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 19021 q152 q145 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q151
              have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q90 _ q124 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ q89 _
                (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ _ _ q41)))
              have q155 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 4096 q152 (q22 + (q124 + (q89 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q154
              have q156 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
              have q157 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q153 q155 q156
              have q158 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q147 q157
              have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q47
              have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q89 _ q159
              have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q160
              have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q161
              have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q20 _ q8 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 286720000 _ _ q6 _
                (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 _)))
              have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q124 + (q89 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q163
              have q165 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q94 q97
              have q166 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q162 q164 q165
              have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 40960000 (log B)
              have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q6 _ q167
              have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q168
              have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9152271914772 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13204836120000 (log
                (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q169
              have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q124 + q17) _ q170
              have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q12 _ q61 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q11))
              have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q174
              have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q61 _ q12 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q14))
              have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q176
              have q183 := fun (q1 : ¬J * q2 ^ 2 ≤ H) => have q83 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q82 q1 :); have q84 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q83 :);
                have q85 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q69 q84 :); have q86 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q85 :); have q87 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q86 :);
                have q88 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q56 q68 q87 :); have q116 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q115 q85 (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q2 1) :);
                have q117 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q107 q85 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q116) :); have q118 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q99 q117 :);
                have q119 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q118 :); have q120 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payPlus 40960000 _ _ _ _ q5
                (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q38 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q21 q34 _ _ q26)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q38 _ _ q5 q60)) q93
                (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q119) :); have q136 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q120 q135 :); have q137 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q88 q136 :);
                have q138 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q53 q137 :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q116 hJ' :); have q173 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q17 _ q124 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q16 q89 _ _ q64))) q171 q172 :);
                have q178 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q175 q177 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ q13 q118 q84) :); have q179 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q173 q178 :);
                have q180 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q166 q179 :); have q181 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q158 q180 :); have q182 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q138 q181 :);
                (OAI.NumberTheory.HeckeWeil.Money.crash _ q182 :)
              exact Classical.byContradiction q183)), f, ?_, ?_, ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _ qi2
     let q3 := log (Nat.cast m)
     let q4 := 1 + q3
     let q5 := log (Nat.cast (finrank ℂ ↥(AV.sec X m 1)))
     let q6 := adelicCost ↥V
     let q7 := ∑ p ∈ insert p S, Nat.cast r * log (Nat.cast p.val)
     let q8 := log (B ^ 8)
     let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q8
     have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 32768000 (log B)
     let q11 := q4 ^ 2
     let q12 := log q11
     let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q12
     have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q10
     have q15 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q14
     have q16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1))) _ q15
     let q17 := log q4
     let q18 := B ^ 8 * q11
     let q19 := log q18
     let q20 := log q5
     let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q20
     let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q19 + q21
     let q23 := log (B ^ 2)
     let q24 := log (B ^ 2 * q4)
     let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q24
     let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q23 + q25 + (OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 8192000 q17 + q22 + q26
     have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q16
     let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
     let q30 := q29 + q13
     let q31 := q9 + (OAI.NumberTheory.HeckeWeil.Money.scale 32768000 (log B) + q13)
     let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000
       (log 1)) + q31
     have q33 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000 8 (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1)) + (q9 + q30) + q27) (q32 + q27) (log B) q28
     have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q8
     have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q34
     have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1))) _ q35
     have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q36
     have q38 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
     have q39 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q37 q38
     let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 8192000 q8
     let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000
       (log 1)) + (q40 + q30)
     have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192000 _ _ q26 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192000 _ _ q22 q17
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192000 q17)))
     let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
     let q44 := q43 + q22
     let q45 := q44 + q26
     have q46 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000 2 (q41 + q45) (q41 + q27) q17 q42
     have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 q30 _ q40 q12
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 q13 _ q29 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q12)))
     have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q47
     have q49 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q46 q48 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q12 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 2))
     have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000 q23
     have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q50
     have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q51
     have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q52
     let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 8192000 q12
     let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000
       (log 1)) + (q40 + (q29 + q54))
     have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ q53
     have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192000 _ _ q40 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192000 q29 _ q54 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192000 _)))
     let q58 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q23 + q25
     let q59 := q44 + (q58 + (OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ q57
     let q61 := q40 + (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log B) + q54)
     have q62 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000 2 (q55 + q59) (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1)) + q61 + q59) (log B) q60
     have q63 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 2)
     have q64 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q56 q62 q63
     have q65 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q49 q64
     have q66 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q39 q65
     have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 (log 1)
     have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q67
     have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1) _ q68
     have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q69
     have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ q70
     have q72 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
     have q73 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 4096000 _) q71 q72
     have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1046625816000 49152000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log 1)) _ q74
     have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1) _ q75
     have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q76
     let q78 := q44 + (q58 + (OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q77
     let q80 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046625816000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q61
     let q81 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046674968000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q61
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payScale 24576000 2 (q80 + q78) (q81 + q78) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q79
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q83
     have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q84
     have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q85
     have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q86
     have q88 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q82 q87
     have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 24576000 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q89
     have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q90
     have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q91
     have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q92
     have q94 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q88 q93 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
     have q95 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q73 q94
     have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000 q24
     have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q23) _ q96
     have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49152000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q97
     have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q98
     have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q99
     have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q24) _ q50
     have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49152000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q101
     have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q102
     have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q103
     let q105 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q23 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q24
     let q106 := q105 + (OAI.NumberTheory.HeckeWeil.Money.scale 49152000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q106 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q43 _ q22 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000 q17))
     have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q107
     have q109 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 q108
     have q110 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
     have q111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q112 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q111 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
     have q113 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q112 hB
     have q114 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q110 q113
     have q115 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q114
     have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 117355692 10000 1
     let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3
     have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q121
     have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q123
     have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q3
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1) _ q125
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q126
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q124 q127
     let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q122
     let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q4
     let q132 := q131 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q133 := q130 + q132
     have q134 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 6931 q133 (OAI.NumberTheory.HeckeWeil.Money.scale 117355692 1 + q122 + q132) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ q122 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117355692 _)))
     let q135 := q130 + (q131 + OAI.NumberTheory.HeckeWeil.Money.scale 338640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q136 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 10000 q133 q135 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 q132 _ q130 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 _ _ q131 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 169320000 _)))
     let q139 := q131 + OAI.NumberTheory.HeckeWeil.Money.scale 169330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q140 := q130 + q139
     have q141 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 10000 q140 q135 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q130 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q131 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169330000 169310000 _)))
     have q142 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 6932 q140 (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + q122 + q139) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 q130 _ q139 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 _ _ q122 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117365692 _)))
     have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q4
     have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q145
     have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3) _ q146
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payZero 10000
       (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     have q155 := fun (q116 : q4 = q4) (q117 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q118 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q119 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q3) =>
       have q129 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q128 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q4))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q116) :); have q137 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q134 q136 q117 :);
       have q138 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q129 q137 :); have q143 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q141 q142 q118 :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q132 q139 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q131 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 10000 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q132 q3 q126) q119 :); have q153 := (fun (q120 : q4 ≤ 0) => have q149 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q147 q148 q120 :);
       have q150 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q144 q149 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q143 q150 :); have q152 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q138 q151 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q152 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q153 :)
     have q156 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q157 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q158 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
     have q159 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q157 q158
     have q160 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q159 hm
     have q161 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q156 q160
     have q162 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q155 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q161
     have q163 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q115 q162
     have q164 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q163
     have q165 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q164
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q100 q109 q165
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q12
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log B)) _ q167
     have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q168
     have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046625816000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log 1))) _ q169
     let q171 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q17
     let q172 := q171 + q22
     let q173 := q172 + q106
     have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q173 _ q170
     have q175 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 _ _ _ q8
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q9 q40 _ q8 q34))) q174
     have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q106 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 q22 _ q171 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 _ _ q21 q19
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q19)))
     let q177 := q9 + (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log B) + q13)
     let q178 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046625816000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q177
     have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q176
     have q180 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 8 q114
     have q181 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q162
     have q182 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q180 q181
     have q183 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q182
     have q184 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q175 q179 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q183)
     have q185 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q166 q184
     have q186 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q95 q185
     have q187 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q66 q186
     let q188 := q171 + (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 q19 + q21)
     let q189 := q188 + q106
     have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 725441903508 1
     have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1046625816000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) _ q190
     have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q191
     have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q189 _ q192
     let q194 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046625816000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q177 + q189
     have q195 := OAI.NumberTheory.HeckeWeil.Money.payScale 104666268 6931 q194 (q178 + q189) 1 q193
     have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1046625816000 1046662680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log 1)) _ q196
     have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q197
     have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q198
     have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q189 _ q199
     let q201 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2093288496000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q177 + q189
     have q202 := OAI.NumberTheory.HeckeWeil.Money.payScale 104666268 10000 q194 q201 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q200
     have q203 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q195 q202 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
     have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1046776806000 1046511690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log 1)) _ q204
     have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q205
     have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q206
     have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q189 _ q207
     let q209 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046776806000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q177 + q189
     have q210 := OAI.NumberTheory.HeckeWeil.Money.payScale 104651169 10000 q209 q201 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q208
     let q211 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046776806000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q177 + q189
     have q212 := OAI.NumberTheory.HeckeWeil.Money.payScale 104651169 6932 q209 q211 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 725441903508 _ _ q189 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 725441903508 _ _ q177 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 725441903508 _ _ _ _ q190)))
     have q213 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q210 q212 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1046662680000 114126000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log 1)) _ q214
     have q216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1) _ q215
     have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q216
     have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q189 _ q217
     let q219 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046662680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q177
     let q220 := q219 + q189
     have q221 := OAI.NumberTheory.HeckeWeil.Money.payScale 6000 19021 q220 q211 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q218
     have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 24576000 q106 _ q188 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 24576000 _ _ q105 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 24576000 _ _ _ _ q83)))
     have q223 := OAI.NumberTheory.HeckeWeil.Money.payScale 6000 4096 q220 (q219 + (q188 + (q105 + (OAI.NumberTheory.HeckeWeil.Money.scale 49152000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q222
     have q224 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q225 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q221 q223 q224
     have q226 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q213 q225
     have q227 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q203 q226
     have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q89
     have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q105 _ q228
     have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q188 _ q229
     have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ q230
     have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192000 24576000 (log B)
     have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q232
     have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q233
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046662680000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log 1))) _ q234
     let q236 := q105 + (OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q188 + q236) _ q235
     have q238 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q110 q113
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q231 q237 q238
     have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 q22 _ q171 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 _ _ q21 q19
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q19)))
     let q241 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046662680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q31
     have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q241 _ q240
     have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1046662680000 8192000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log 1)) _ q243
     have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1) _ q244
     have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q31 _ q245
     let q247 := q172 + q236
     have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q247 _ q246
     let q249 := OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046670872000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 8192000
       (log 1)) + q31
     have q250 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000 2 (q241 + q247) (q249 + q247) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q248
     have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 q22 _ q171 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 q21 _ _ q20
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q20)))
     have q252 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _ q251
     have q253 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q250 q252
     have q254 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18
     let q256 := q11 * J
     let q257 := q256 + q5
     let q259 := q257 + q6
     let q261 := q259 + q7
     let q264 := E * q11
     let q268 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q264
     let q270 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q256
     let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q5
     let q273 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q259
     let q274 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q7
     let q275 := q273 + q274
     let q276 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q261
     let q277 := OAI.NumberTheory.HeckeWeil.Money.scale 16 q264
     let q278 := q276 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q18 + q277)
     let q279 := q275 + q278
     have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q257
     let q281 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q6
     have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q281 _ q280
     have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q270 + q272) _ q282
     have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q283
     have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q257 + q281) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q270 _ q272 q256 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q256))
     have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q285
     have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8 q256) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q5)
     have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q257 + q281) _ q287
     have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q288
     have q290 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q286 q289
     let q293 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q5
     let q294 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q256 + q293
     have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q294 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q257 + q281)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q275 q278 q259
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q273 q274 q259 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q259)))
     let q296 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q259 + q274 + q278
     let q297 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q257
     have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q297 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q6)
     have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q294 _ q298
     have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q296 _ q299
     have q301 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ q257 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q294 q257 q282)) q300
     let q305 := q294 + (q297 + OAI.NumberTheory.HeckeWeil.Money.scale 8 q6)
     have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q261
     have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q18 + q277) _ q306
     have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q259 + q274) _ q307
     have q309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q308
     have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q261 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q18 + q277)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q273 q274 q259
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q259))
     have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q310
     have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q261 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q18 + q277)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q274 _ q273 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q7))
     have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q312
     have q314 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q311 q313
     let q317 := q273 + OAI.NumberTheory.HeckeWeil.Money.scale 8 q7
     have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q261) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q277 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q18))
     have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q317 _ q318
     have q320 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q319
     have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16 4 q264
     let q323 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q18
     have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q323 _ q322
     have q325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q276 _ q324
     have q326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q317 _ q325
     let q327 := q297 + q281
     let q328 := q294 + q327
     have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q326
     have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q276 + (q323 + OAI.NumberTheory.HeckeWeil.Money.scale 20 q264)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q274 _ q273 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q7))
     have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q334
     have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q276 q264 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q323 q264
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20 4 q264)))
     have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q336
     have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8 _ _ q276 q264 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8 _ _ q323 q264
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24 8 q264)))
     have q340 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q339
     have q343 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 16 _ _ q276 q264 (@OAI.NumberTheory.HeckeWeil.Money.payRight 16 q277 _ q323 q264
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 16 16 q264)))
     have q344 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q343
     let q345 := q276 + (q323 + q277)
     have q346 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 8 (q328 + (q275 + q345)) (q328 + (q275 + (q276 + (q323 + OAI.NumberTheory.HeckeWeil.Money.scale 32 q264)))) q264 q344
     have q347 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q276 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q323 _ q277 q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q18)))
     have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q347
     let q350 := q275 + (q276 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q18 + q277))
     have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q350 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q294 q327 q256 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q270 _ q293 q256
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q256)))
     let q352 := q270 + q293 + q327
     have q353 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (q352 + q350) (q328 + q350) q256 q351
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q276 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q277 q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q18)))
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q354
     let q357 := q270 + q272 + q327
     let q358 := q275 + (q276 + (OAI.NumberTheory.HeckeWeil.Money.scale 3 q18 + q277))
     have q359 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (q357 + q358) (q352 + q358) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q352 _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q327 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q272 q293 q270 q5 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q5))))
     have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q276 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q277 q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q18)))
     have q361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q357 _ q360
     have q369 := fun (q255 : q257 = q257) (q258 : q259 = q259) (q260 : q261 = q261) (q262 : q18 < q261) (q263 : q6 ≤ q264) (q265 : q7 ≤ q264) (q266 : 0 < q264) (q267 : q268 < q18) (q269 : q270 < q18) =>
       have q291 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q255 :); have q292 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q284 q290 q291 :); have q302 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q258 :);
       have q303 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q295 q301 q302 :); have q304 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q292 q303 :); have q315 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q260 :);
       have q316 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q309 q314 q315 :); have q321 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q320 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q305 q261
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q317 q261 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q276 _ q261 q306))) q262 :); have q330 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q305 _ q6 q299) q329 q263 :); have q331 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q321 q330 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q316 q331 :);
       have q333 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q304 q332 :); have q338 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q335 q337 q265 :); have q341 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 8 _) q340 q266 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q338 q341 :); have q349 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q346 q348 q267 :);
       have q356 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q353 q355 q269 :); have q367 := (fun (q271 : q272 < q18) => have q362 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q359 q361 q271 :);
       have q363 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q356 q362 :); have q364 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q349 q363 :); have q365 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q342 q364 :);
       have q366 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q333 q365 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q366 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q367 :)
     have q370 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q257
     have q371 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q259
     have q372 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q261
     have q373 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr J) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q11
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q4 _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q157)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 1)))
     have q374 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm J q11
     have q375 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q373 q374
     have q376 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q375 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
     have q377 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q376 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)
     have q378 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q377 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)
     have q379 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 8
     have q380 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
     have q381 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q380
     have q382 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 7
     have q383 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q381 q382
     have q384 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q379 q383
     have q385 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q384 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q4 _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q157) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 1)))
     have q386 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q378 q385
     have q389 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr E) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q11
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q4 _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q157)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 1)))
     have q390 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6) q389
     have q391 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q390 hcost
     have q392 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hE
     have q393 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q392 q181
     let q395 := log q264
     let q396 := OAI.NumberTheory.HeckeWeil.Money.scale 3 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q395
     have q402 := fun (q394 : q396 < q19) (q397 : 0 < q18) => have q400 := (fun (q398 : q18 ≤ q268) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q18 q19 q254 _ q268 q396
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q264 q395 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q264) 3) q397 q398) q394 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q400 :)
     let q405 := q8 + q12
     let q414 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q8
     have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 327680000 (log B)
     let q416 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q12
     have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q416 _ q415
     have q418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q414 _ q417
     have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353154840000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q418
     let q420 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q19
     let q421 := q420 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q395
     let q422 := q421 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q422 _ q419
     let q424 := q29 + q416
     let q425 := q414 + q424
     let q426 := q414 + (OAI.NumberTheory.HeckeWeil.Money.scale 327680000 (log B) + q416)
     have q427 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 8 (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353154840000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q422) (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353154840000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q426 + q422) (log B) q423
     have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q8
     have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q424 _ q428
     have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353154840000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q429
     have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q422 _ q430
     let q433 := q421 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12352581400000 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1) _ q434
     let q436 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q8 + q424
     have q437 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q436 _ q435
     have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q433 _ q437
     let q439 := OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12352581400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q436
     let q440 := OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353154840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q436
     have q441 := OAI.NumberTheory.HeckeWeil.Money.payScale 286720000 2 (q439 + q433) (q440 + q433) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q438
     have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q442
     have q444 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)) _ q443
     have q445 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q421 _ q444
     have q446 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q440 _ q445
     have q447 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q441 q446
     have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q448
     have q450 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)) _ q449
     have q451 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q421 _ q450
     have q452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q439 _ q451
     have q455 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q8) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q416 q29 q12
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q12))
     have q456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12352581400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q455
     let q457 := q421 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q457 _ q456
     have q459 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q8
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q414 _ _ q8 q428))) q458
     let q460 := q414 + (q29 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q12)
     let q461 := OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12352581400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q460
     have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q19
     have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q395) _ q462
     have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q463
     have q465 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q461 _ q464
     have q467 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q395
     let q468 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q19
     have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q468 _ q467
     have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q469
     have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q461 _ q470
     let q472 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q395
     let q473 := q468 + q472
     have q474 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log E)
     have q475 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q474
     have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q475
     have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q461 _ q476
     have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12352581400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q424 q414 q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q416 q29 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q12)))
     let q479 := q473 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q479 _ q478
     have q481 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q477 q480
     have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8561886451476 1
     have q484 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12352581400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q483
     have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q484
     have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q479 _ q485
     let q487 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12352581400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q479
     have q488 := OAI.NumberTheory.HeckeWeil.Money.payScale 1235303196 6931 q487 (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12352581400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q479) 1 q486
     have q489 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12352581400000 12353031960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q490 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q489
     have q491 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q490
     have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q479 _ q491
     let q493 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 24705613360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q479
     have q494 := OAI.NumberTheory.HeckeWeil.Money.payScale 1235303196 10000 q487 q493 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q492
     have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12354363430000 12351249930000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q499
     have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q500
     have q502 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q479 _ q501
     let q503 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12354363430000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q479
     have q504 := OAI.NumberTheory.HeckeWeil.Money.payScale 1235124993 10000 q503 q493 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q502
     let q505 := OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12354363430000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q479
     have q506 := OAI.NumberTheory.HeckeWeil.Money.payScale 1235124993 6932 q503 q505 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8561886451476 _ _ q479 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8561886451476 _ _ q425 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8561886451476 _ _ _ _ q483)))
     have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12353031960000 1331470000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1) _ q508
     have q510 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q509
     have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q479 _ q510
     let q512 := OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353031960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425
     let q513 := q512 + q479
     have q514 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 19021 q513 q505 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q511
     have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q442
     have q516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)) _ q515
     have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q516
     have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q512 _ q517
     have q519 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 4096 q513 (q512 + (q473 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q518
     have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q448
     have q523 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)) _ q522
     have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q523
     have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q512 _ q524
     have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353031960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q424 _ q414 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 286720000 q29 _ q416 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 _)))
     let q527 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q473 + q527) _ q526
     let q530 := q420 + q472 + q527
     have q531 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12353031960000 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q532 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1) _ q531
     let q533 := q414 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log B) + q416)
     have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q533 _ q532
     have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q530 _ q534
     let q536 := OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353031960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q533
     let q537 := OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353154840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q533
     have q538 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 3 (q536 + q530) (q537 + q530) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q535
     have q539 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q538 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q530 _ q537 q395 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q421 q527 q395
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q472 _ q420 q395 q467)))
     have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 40960000 (log B)
     have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q416 _ q541
     have q543 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q414 _ q542
     have q544 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8561886451476 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12353154840000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q543
     have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q422 _ q544
     have q553 := fun (q403 : q395 = log E + q12) (q404 : q19 = q405) (q406 : log E ≤ log B) (q407 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B) (q408 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q409 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       (q410 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q411 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q412 : q8 = OAI.NumberTheory.HeckeWeil.Money.scale 8 (log B)) =>
       have q432 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q427 q431 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q412) :); have q453 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q447 q452
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q409) :); have q454 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q432 q453 :); have q466 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q459 q465
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q404) :); have q482 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q471 q481 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q395 _ q403) :);
       have q495 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q488 q494 q411 :); have q496 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q482 q495 :); have q497 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q466 q496 :);
       have q498 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q454 q497 :); have q507 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q504 q506 q410 :);
       have q520 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q514 q519 q408 :); have q521 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q507 q520 :);
       have q529 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q525 q528 q407 :); have q546 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q422 _ q537 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q527 q421 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _ q474))) q545 q406 :); have q551 := (fun (q413 : q19 ≤ q396) =>
       have q540 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q473 q527 q19
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q420 q468 q472 q19 q462))) q539 q413 :); have q547 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q540 q546 :);
       have q548 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q529 q547 :); have q549 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q521 q548 :); have q550 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q498 q549 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q550 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q551 :)
     have q554 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q393
     have q555 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q392 hE'
     have q556 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
     have q557 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q553 q554 q183 q555 q238 q224 q556 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
       (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
     have q558 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q402 q557 q182
     let q560 := log q256
     let q561 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q560
     have q567 := fun (q559 : q561 < q19) (q562 : 0 < q18) => have q565 := (fun (q563 : q18 ≤ q270) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q18 q19 q254 _ q270 q561
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q256 q560 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q256) 2) q562 q563) q559 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q565 :)
     let q578 := q420 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q560
     let q579 := q578 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J) + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q580 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 8 (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12637048600000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q579) (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12637048600000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q426 + q579) (log B) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 327680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 327680000 q425 q426 _ _ q418))
     have q581 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12637048600000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q429
     have q582 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q579 _ q581
     let q584 := q578 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J) + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q585 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12636475160000 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q586 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1) _ q585
     have q587 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q436 _ q586
     have q588 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q584 _ q587
     let q589 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q436
     let q590 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12637048600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q436
     have q591 := OAI.NumberTheory.HeckeWeil.Money.payScale 286720000 2 (q589 + q584) (q590 + q584) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q588
     have q592 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J)) _ q443
     have q593 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q578 _ q592
     have q594 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q590 _ q593
     have q595 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q591 q594
     let q598 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J) + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q599 := q578 + q598
     have q600 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q29 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q12) _ q428
     have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q600
     have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q599 _ q601
     have q603 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q455
     have q604 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q599 _ q603
     have q605 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q602 q604
     let q607 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q460
     have q608 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q607 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q598 q560 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q468 q560
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q560)))
     have q609 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q424 q414 q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q416 q29 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q12)))
     let q610 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q560
     let q611 := q468 + q610
     have q612 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q611 + q598) _ q609
     let q613 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425
     have q614 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q613 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q598 _ q611 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 _)))
     have q615 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q612 q614
     let q617 := q611 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log J) + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q618 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8758681605908 1
     have q619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q618
     have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q619
     have q621 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q617 _ q620
     let q622 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q617
     have q623 := OAI.NumberTheory.HeckeWeil.Money.payScale 1263696668 6931 q622 (q613 + q617) 1 q621
     have q624 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12636475160000 12636966680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q625 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q624
     have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q625
     have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q617 _ q626
     let q628 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 25273441840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q617
     have q629 := OAI.NumberTheory.HeckeWeil.Money.payScale 1263696668 10000 q622 q628 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q627
     have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12638298150000 12635143690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q634
     have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q635
     have q637 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q617 _ q636
     let q638 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12638298150000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q617
     have q639 := OAI.NumberTheory.HeckeWeil.Money.payScale 1263514369 10000 q638 q628 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q637
     let q640 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12638298150000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425 + q617
     have q641 := OAI.NumberTheory.HeckeWeil.Money.payScale 1263514369 6932 q638 q640 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8758681605908 _ _ q617 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8758681605908 _ _ q425 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8758681605908 _ _ _ _ q618)))
     have q643 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12636966680000 1331470000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1) _ q643
     have q645 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q644
     have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q617 _ q645
     let q647 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636966680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q425
     let q648 := q647 + q617
     have q649 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 19021 q648 q640 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q646
     have q650 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 4096 q648 (q647 + (q611 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log J) + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q617 _ q647 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ q611 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ _ _ q515)))
     have q653 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636966680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q424 _ q414 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 286720000 q29 _ q416 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 _)))
     let q654 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log J) + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q655 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q611 + q654) _ q653
     let q657 := q420 + q610 + q654
     have q658 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12636966680000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1) _ q658
     have q660 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q533 _ q659
     have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q657 _ q660
     let q662 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636966680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q533
     let q663 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12637048600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q533
     have q664 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q662 + q657) (q663 + q657) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q661
     have q665 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q663 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q578 q654 q560 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q610 _ q420 q560
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q560)))
     have q666 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q664 q665
     have q668 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q663 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q654 q578 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 _)))
     have q676 := fun (q568 : q560 = q12 + log J) (q569 : q19 = q405) (q570 : log J ≤ log B) (q571 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B) (q572 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q573 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       (q574 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q575 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q576 : q8 = OAI.NumberTheory.HeckeWeil.Money.scale 8 (log B)) =>
       have q583 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q580 q582 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q576) :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q595
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q584 _ q589 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ q578 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ _ _ q449)))
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q573) :); have q597 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q583 q596 :); have q606 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q605
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q599 _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q578 _ q598 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q420 q468 _ q19 q462)))
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q569) :); have q616 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q608 q615 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q560 _ q568) :);
       have q630 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q623 q629 q575 :); have q631 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q616 q630 :); have q632 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q606 q631 :);
       have q633 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q597 q632 :); have q642 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q639 q641 q574 :);
       have q651 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q649 q650 q572 :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q642 q651 :); have q656 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ q647 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ q611 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ _ _ q522))) q655 q571 :);
       have q669 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q668 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q663 _ q579 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q533 q426 _ _ q543)) q570 :);
       have q674 := (fun (q577 : q19 ≤ q561) => have q667 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q19
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q611 q654 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q420 q468 q610 q19 q462))) q666 q577 :);
       have q670 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q667 q669 :); have q671 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q656 q670 :); have q672 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q652 q671 :);
       have q673 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q633 q672 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q673 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q674 :)
     have q677 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hJ
     have q678 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q181 q677
     have q679 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q678
     have q680 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q677 hJ'
     have q681 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q676 q679 q183 q680 q238 q224 q556 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
       (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
     have q682 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q567 q681 q182
     have q687 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000 q23) _ q96
     have q688 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 24576000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q687
     have q689 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q172 _ q688
     have q690 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _ q689
     have q691 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 2
     have q692 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q157
     have q693 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 1
     have q694 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q692 q693
     have q695 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q691 q694
     have q696 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q695 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)
     have q697 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q696
     let q699 := OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log q3)
     let q700 := OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 72030098125 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q699)
     have q701 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5120000 (log B)
     let q702 := OAI.NumberTheory.HeckeWeil.Money.scale 2560000 q23
     have q703 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ q701
     let q704 := log (q4 * B ^ 2)
     let q705 := OAI.NumberTheory.HeckeWeil.Money.scale 2560000 q704
     let q706 := q705 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 q17
     have q707 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q706 _ q703
     have q708 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q700 _ q707
     let q709 := OAI.NumberTheory.HeckeWeil.Money.scale 2560000 q20
     let q710 : ℝ := Nat.cast m ^ 2
     let q711 := q710 + 1
     let q712 := log q711
     let q713 := q709 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log q712)
     let q714 : ℝ := Nat.cast (Fintype.card X.ι)
     let q715 := q712 * q714
     let q716 := log q715
     let q717 := OAI.NumberTheory.HeckeWeil.Money.scale 2560000 q716
     let q718 := log q714
     let q719 := q713 + (q717 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 q718)
     let q720 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0 * q3
     let q721 := OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log q720)
     let q722 := q721 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))
     let q723 := q719 + (q722 + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q723 _ q708
     let q725 := q702 + q29
     let q726 := q702 + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log B)
     let q727 := q726 + q706
     let q728 := q700 + q727 + q723
     have q729 := OAI.NumberTheory.HeckeWeil.Money.payScale 2560000 2 (q700 + (q725 + q706) + q723) q728 (log B) q724
     have q730 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q700 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q725 _ q706 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q702 _ q29 q23
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 q23)))
     have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q723 _ q730
     have q732 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 2)
     have q733 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q729 q731 q732
     let q734 := OAI.NumberTheory.HeckeWeil.Money.scale 5120000 q23 + q29 + q706
     have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 72024978125 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q736 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q699 _ q735
     have q737 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1) _ q736
     have q738 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q734 _ q737
     let q739 := q719 + (q722 + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q739 _ q738
     let q741 := OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 72024978125 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q699)
     let q742 := q741 + q734
     let q743 := q700 + q734
     have q744 := OAI.NumberTheory.HeckeWeil.Money.payScale 2560000 2 (q742 + q739) (q743 + q739) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q740
     have q745 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q746 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q745
     have q747 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q722 _ q746
     have q748 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q719 _ q747
     have q749 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q743 _ q748
     have q750 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q744 q749
     have q751 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q752 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q751
     have q753 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q722 _ q752
     have q754 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q719 _ q753
     have q755 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q742 _ q754
     have q756 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q750 q755 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q556)
     have q757 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q741 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ q706 q725 q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 q43 _ q705 q17
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2560000 q17)))
     let q758 := q722 + (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q759 := q719 + q758
     have q760 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q759 _ q757
     have q761 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q741 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q725 _ q706 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q702 _ q29 q23
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 q23)))
     have q762 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q759 _ q761
     have q763 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q760 q762
     have q764 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q741 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ _ q725 q704 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q705 _ q43 q704
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 q704)))
     have q765 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q759 _ q764
     have q766 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q763 q765 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q704 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP q4 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulPP q4 _ q162 q115)))
     have q767 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q756 q766
     have q768 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q733 q767
     have q769 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2560000 q716
     have q770 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 q718) _ q769
     have q771 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q713 _ q770
     have q772 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q758 _ q771
     let q773 := q725 + (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 q704 + q43)
     let q774 := q741 + q773
     have q775 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q774 _ q772
     have q776 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 (log q712)
     have q777 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q709 _ q776
     have q778 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q716 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 q718) _ q777
     have q779 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q758 _ q778
     have q780 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q774 _ q779
     have q781 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 q718
     have q782 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q716) _ q781
     have q783 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q709 + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log q712)) _ q782
     have q784 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q758 _ q783
     have q785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q774 _ q784
     have q786 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q780 q785
     have q787 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q162 q115
     have q791 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q714
     have q792 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast m) 2
     have q793 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q158 q157
     have q794 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (Nat.cast m) 1
     have q795 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q793 q794
     have q796 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q792 q795
     have q797 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q796 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
     have q798 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co log _ _ q797
     have q799 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q791 q798
     have q800 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q714 q712
     have q801 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q799 q800
     have q802 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q801
     have q803 := @Nat.cast_one ℝ instRing.toAddGroupWithOne.toAddMonoidWithOne
     have q804 := @congrArg _ Prop _ _ (fun _a => q5 ≤ q714 * log (Nat.cast m ^ 2 * _a + 1)) q803
     have q805 := @mul_one ℝ instMulZeroOneClassOfSemiring.toMulOneClass (Nat.cast m ^ 2)
     have q806 := @congrArg _ Prop _ _ (fun _a => q5 ≤ q714 * log (_a + 1)) q805
     have q807 := Eq.mp q806 (Eq.mp q804 (@AV.log_finrank_sec_le _ qi1 m 1))
     have q808 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q802 q807
     let q813 := q709 + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log q712) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q716 + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 q718)
     have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2560000 (log q720)
     have q815 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))) _ q814
     have q816 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q815
     have q817 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ q816
     have q818 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q774 _ q817
     have q819 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))
     have q820 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q720)) _ q819
     have q821 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q820
     have q822 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ q821
     have q823 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q774 _ q822
     have q824 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 (log q3)
     have q825 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 72024978125 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q824
     have q826 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1) _ q825
     have q827 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q773 _ q826
     let q828 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q720) + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))
     let q829 := q813 + (q828 + (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q830 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q829 _ q827
     have q831 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q823 q830
     have q839 := fun (q832 : 0 < q715) (q833 : 0 ≤ q714) => have q837 := (fun (q834 : q712 ≤ 0) => have q835 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q834 q833 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q835 q832 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q837 :)
     have q840 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q791
     have q842 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
     have q843 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ instIsStrictOrderedRing
     have q844 := @IsStrictOrderedRing.toZeroLEOneClass _ _ _ instIsStrictOrderedRing
     have q845 := @FloorSemiring.instCharZero ℝ instRing.toSemiring partialOrder FloorRing.toFloorSemiring
     have q846 := @Nat.cast_pos' _ _ _ q842 Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q845) m
     have q847 := Iff.mpr q846 (lt_of_lt_of_le (by omega : (0 < 2)) hm)
     have q848 := @add_pos' _ _ _ q842 _ _ (@pow_pos _ _ _ _ q843 q844 q847 2) (by positivity : (@LT.lt ℝ _ 0 1))
     let q850 : ℝ := Nat.cast m ^ 3
     let q851 := log q850
     let q852 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q851
     have q853 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 3 (q852 + (q122 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q710))) (q852 + (OAI.NumberTheory.HeckeWeil.Money.scale 3 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 1
       (log q710))) q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3 q122 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3 q3)))
     have q854 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (Nat.cast m) 3
     have q855 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q853 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q852 _ _ q851 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q851
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q851))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q854)
     let q856 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 q851
     let q857 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q710)
     have q858 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q856 + (q122 + q857)) (q856 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + q857)) q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q3
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q122 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q3)))
     have q859 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (Nat.cast m) 2
     have q860 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q859
     have q861 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q122 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))) q858 q860
     have q862 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q855 q861
     have q863 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q856 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q857 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q3))) q161
     let q864 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q3 + q857
     have q865 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q851 + q864) (q852 + q864) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q852 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)))
     have q866 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q865 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q864 _ q852 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q857 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)))
     have q867 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q850
     have q868 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q710
     have q869 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q868 1
     have q870 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (Nat.cast m) 1
     have q871 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q156 q160
     have q872 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q870 q871
     let q877 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q710
     have q878 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q710
     have q879 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q878
     have q880 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q711 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q850) _ q879
     have q881 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q710) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)
     have q882 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q711 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q850) _ q881
     have q883 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q880 q882
     have q886 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q850
     have q887 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q711) _ q886
     have q888 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q710) _ q887
     have q889 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q711
     have q890 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q850) _ q889
     have q891 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q710) _ q890
     let q894 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q710
     let q895 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q711 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q850
     have q896 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q894 + q895) (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q710 + q895) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ q881)
     have q897 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q850
     have q898 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q711) _ q897
     have q899 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q894 _ q898
     let q901 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q711 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q850
     have q902 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q877 + q901) (q894 + q901) q710 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q894 _ q710 q879)
     have q903 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q850
     have q904 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q711) _ q903
     have q905 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q877) _ q904
     have q911 := fun (q873 : q711 = q711) (q874 : q850 < q711) (q875 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 < q850) => have q884 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q873 :);
       have q885 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q711 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q711
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q711))) q883 q884 :); have q892 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q888 q891 q874 :); have q893 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q885 q892 :);
       have q900 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q896 q899 q875 :); have q909 := (fun (q876 : q877 ≤ q850) => have q906 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q902 q905 q876 :);
       have q907 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q900 q906 :); have q908 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q893 q907 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q908 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q909 :)
     have q912 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q711
     have q913 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast m) 3
     have q914 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 2
     have q915 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q158 q914
     have q916 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (Nat.cast m) 2
     have q917 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q915 q916
     have q918 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q913 q917
     have q919 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q797 q918
     have q928 := fun (q922 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < q851) (q923 : 0 < q850) => have q926 := (fun
       (q924 : q850 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 1) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q850 q851 q867 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 1) q923 q924) q922 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q926 :)
     have q935 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15000 q3
     have q936 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 q851) _ q935
     have q937 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log 1)) _ q936
     have q938 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q937
     let q939 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q851 + OAI.NumberTheory.HeckeWeil.Money.scale 15000 q3
     have q940 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 3 (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 5000 q851 + q122)))
       (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log 1) + q939)) q3 q938
     have q941 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q851
     have q942 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q941
     have q943 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log 1)) _ q942
     have q944 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q943
     have q947 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 (log 1)
     have q948 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q851 + q122) _ q947
     have q949 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q948
     let q950 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q851 + q122)
     have q951 := OAI.NumberTheory.HeckeWeil.Money.payZero 5000 (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q950)
     let q953 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q950
     have q954 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 q953 (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q950) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ q950 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
     let q955 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 138645000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q950
     have q956 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 q953 q955 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 69320000 _ _ q950 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69325000 69320000 _)))
     let q960 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69335000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q950
     have q961 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 q960 q955 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 69310000 _ _ q950 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69335000 69310000 _)))
     have q962 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 q960 (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69335000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q950) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ q950 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
     have q964 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 15000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q965 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ q964
     have q966 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q950 _ q965
     have q967 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q851) _ q935
     have q968 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q967
     have q969 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q968
     let q971 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + q939
     have q972 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 1 (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q971)
       (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 69325000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q971) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 5000 _)))
     have q973 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q972 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q971 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q939 _ q947))
     have q980 := fun (q929 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q3) (q930 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q931 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q932 : log 1 = 0) (q933 : q851 = OAI.NumberTheory.HeckeWeil.Money.scale 3 q3) => have q945 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q940 q944
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q933) :); have q946 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q932 :); have q952 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q949 q951 q946 :);
       have q957 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q954 q956 q931 :); have q958 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q952 q957 :); have q959 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q945 q958 :);
       have q963 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q961 q962 q930 :); have q970 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q966 q969 q929 :); have q978 := (fun
       (q934 : q851 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) => have q974 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ q851 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q939 _ _ q851 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ q851 q941))) q973 q934 :);
       have q975 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q970 q974 :); have q976 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q963 q975 :); have q977 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q959 q976 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q977 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q978 :)
     have q981 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q980 q161 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q854
     have q982 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q928 q981 q872
     have q988 := fun (q849 : @Not (@LE.le ℝ _ (Nat.cast m ^ 2 + 1) (Nat.cast m ^ 3))) => have q920 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q919 q849 :); have q921 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q920 :);
       have q983 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q911 q912 q921 q982 :); have q984 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q867 _ q877 _ q869 q872 q983 :);
       have q985 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q851 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q851
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q851))) q866 q984 :); have q986 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q863 q985 :); have q987 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q862 q986 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q987 :)
     have q989 := Eq.mp (@congrArg ℝ Prop _ _ _ (@log_pow _ _)) (log_le_log q848 (Classical.byContradiction q988))
     have q990 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ q712 q720 q798 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q3 q3
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3))) q989
     have q996 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 49919473988 1
     let q997 := OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log q3)
     let q998 := OAI.NumberTheory.HeckeWeil.Money.scale 72024978125 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q997
     have q999 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q998 _ q996
     have q1000 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q773 _ q999
     have q1001 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q829 _ q1000
     let q1002 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q998 + q773 + q829
     have q1003 := OAI.NumberTheory.HeckeWeil.Money.payScale 7202348 6931 q1002 (OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1 + q998 + q773 + q829) 1 q1001
     have q1004 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 72024978125 72023480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1005 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q997 _ q1004
     have q1006 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1005
     have q1007 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q773 _ q1006
     have q1008 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q829 _ q1007
     let q1009 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 144048458125 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q997) + q773 + q829
     have q1010 := OAI.NumberTheory.HeckeWeil.Money.payScale 7202348 10000 q1002 q1009 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1008
     have q1011 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1003 q1010 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
     have q1012 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 72035368125 72013090000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1013 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q997 _ q1012
     have q1014 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1013
     have q1015 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q773 _ q1014
     have q1016 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q829 _ q1015
     let q1017 := OAI.NumberTheory.HeckeWeil.Money.scale 72035368125 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q997
     let q1018 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1017 + q773 + q829
     have q1019 := OAI.NumberTheory.HeckeWeil.Money.payScale 7201309 10000 q1018 q1009 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1016
     let q1020 := OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1 + q1017 + q773 + q829
     have q1021 := OAI.NumberTheory.HeckeWeil.Money.payScale 7201309 6932 q1018 q1020 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 49919473988 _ _ q829 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 49919473988 _ _ q773 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 49919473988 _ _ q1017 _ q996)))
     have q1022 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1019 q1021 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q1023 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1011 q1022
     have q1026 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 72023480000 11888125 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1027 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q997 _ q1026
     have q1028 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1) _ q1027
     have q1029 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q773 _ q1028
     have q1030 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q829 _ q1029
     let q1031 := OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 72023480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q997)
     let q1032 := q1031 + q773
     let q1033 := q1032 + q829
     have q1034 := OAI.NumberTheory.HeckeWeil.Money.payScale 625 19021 q1033 q1020 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1030
     have q1035 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q745
     have q1036 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q828 _ q1035
     have q1037 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ q1036
     have q1038 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1032 _ q1037
     have q1039 := OAI.NumberTheory.HeckeWeil.Money.payScale 625 4096 q1033 (q1032 + (q813 + (q828 + (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q1038
     have q1040 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1034 q1039 q224
     have q1041 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q751
     have q1042 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q828 _ q1041
     have q1043 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ q1042
     have q1044 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1032 _ q1043
     have q1045 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2560000 (log B)
     have q1046 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ q1045
     have q1047 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 q704 + q43) _ q1046
     have q1048 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1031 _ q1047
     let q1049 := q828 + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q1050 := q813 + q1049
     have q1051 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1050 _ q1048
     have q1052 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1044 q1051 q238
     have q1053 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1040 q1052
     have q1054 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q702 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log B)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q705 _ q43 q704
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 q704))
     have q1055 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1031 _ q1054
     have q1056 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1050 _ q1055
     have q1057 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 q20
     have q1058 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log q712)) _ q1057
     have q1059 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q716 + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 q718) _ q1058
     have q1060 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1049 _ q1059
     let q1061 := q705 + q43
     let q1062 := q1031 + (q702 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log B) + q1061)
     have q1063 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1062 _ q1060
     have q1065 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1062 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q813 _ q1049 q716 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ _ _ q716
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 _ q717 _ q716 q769)))
     have q1070 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))) _ q814
     have q1071 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q1070
     have q1072 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q713 + (q717 + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 q718)) _ q1071
     have q1073 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1062 _ q1072
     let q1076 := q721 + OAI.NumberTheory.HeckeWeil.Money.scale 5120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q1077 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1076 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ _ q713 q718 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ _ q717 q718 q781))
     have q1078 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1062 _ q1077
     have q1079 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1031 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 _ q726 q1061 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ _ q702 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000 2560000 _)))
     let q1080 := q719 + q1076
     have q1081 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1080 _ q1079
     have q1089 := fun (q1082 : 0 < q715) (q1083 : 0 ≤ q712) => have q1087 := (fun (q1084 : q714 ≤ 0) => have q1085 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q1083 q1084 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q1085 q1082 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1087 :)
     let q1094 := q726 + q1061
     have q1095 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 72023480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q824
     have q1096 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1) _ q1095
     have q1097 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1094 _ q1096
     have q1098 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1080 _ q1097
     have q1099 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 72023480000 2560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q699 _ q1099
     have q1101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1) _ q1100
     have q1102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1094 _ q1101
     have q1103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1080 _ q1102
     let q1104 := OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 72026040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q699)
     have q1105 := OAI.NumberTheory.HeckeWeil.Money.payScale 2560000 1 (OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 72023480000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q699) + q1094 + q1080) (q1104 + q1094 + q1080) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1103
     have q1106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q726 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 q43 _ q705 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2560000 q17))
     have q1107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1104 _ q1106
     have q1108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1080 _ q1107
     have q1109 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1105 q1108
     have q1112 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 2 0 q3
     have q1117 := fun (q1110 : 0 < q720) => have q1115 := (fun (q1111 : q3 ≤ 0) => have q1113 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q1112 q1111 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q1113 q1110 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1115 :)
     let q1124 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q4
     have q1125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 186665692 20000 1
     have q1126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q1125
     have q1127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q131 + OAI.NumberTheory.HeckeWeil.Money.scale 269320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1126
     have q1128 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20000 q3
     have q1129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 186685692 1) _ q1128
     have q1130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q131 + OAI.NumberTheory.HeckeWeil.Money.scale 269320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1129
     have q1131 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1127 q1130
     let q1134 := OAI.NumberTheory.HeckeWeil.Money.scale 40000 q4
     let q1135 := q1134 + OAI.NumberTheory.HeckeWeil.Money.scale 269320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q1136 := q130 + q1135
     have q1137 := OAI.NumberTheory.HeckeWeil.Money.payScale 26932 6931 q1136 (OAI.NumberTheory.HeckeWeil.Money.scale 186665692 1 + q122 + q1135) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 186665692 q130 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 186665692 _ _ q122 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 186665692 _)))
     let q1138 := q130 + (q1134 + OAI.NumberTheory.HeckeWeil.Money.scale 538640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1139 := OAI.NumberTheory.HeckeWeil.Money.payScale 26932 10000 q1136 q1138 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 269320000 q1135 _ q130 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 269320000 _ _ q1134 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 269320000 269320000 _)))
     let q1142 := q1134 + OAI.NumberTheory.HeckeWeil.Money.scale 269330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q1143 := q130 + q1142
     have q1144 := OAI.NumberTheory.HeckeWeil.Money.payScale 26931 10000 q1143 q1138 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 269310000 _ _ q130 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 269310000 _ _ q1134 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 269330000 269310000 _)))
     have q1145 := OAI.NumberTheory.HeckeWeil.Money.payScale 26931 6932 q1143 (OAI.NumberTheory.HeckeWeil.Money.scale 186685692 1 + q122 + q1142) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 186685692 q130 _ q1142 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 186685692 _ _ q122 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 186685692 _)))
     have q1147 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 269320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1134 _ q1147
     have q1149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 186685692 1 + q122) _ q1148
     have q1150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 186685692 1) _ q125
     have q1151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1135 _ q1150
     let q1153 := OAI.NumberTheory.HeckeWeil.Money.scale 186685692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3
     have q1154 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 2 (q1153 + (q131 + OAI.NumberTheory.HeckeWeil.Money.scale 269320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (q1153 + q1135) q4
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 _ q1135 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20000 q131 q1134 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 q4)))
     have q1161 := fun (q1119 : q4 = q4) (q1120 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q1121 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q1122 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q3) => have q1132 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1119 :); have q1133 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1131
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20000 q131 _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 q4))) q1132 :);
       have q1140 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1137 q1139 q1120 :); have q1141 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1133 q1140 :);
       have q1146 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1144 q1145 q1121 :); have q1152 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1149 q1151 q1122 :); have q1159 := (fun (q1123 : q1124 < q3) =>
       have q1155 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1154 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1153 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q3
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q3))) q1123 :); have q1156 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1152 q1155 :); have q1157 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1146 q1156 :);
       have q1158 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1141 q1157 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1158 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1159 :)
     have q1162 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1161 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q161
     let q1165 := q1104 + q727
     have q1166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1165 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ q1076 q719 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q722 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ _ q721 _ q819)))
     let q1167 := q1165 + q723
     have q1168 := OAI.NumberTheory.HeckeWeil.Money.payScale 625 4096 q1167 (q1165 + q1080) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) q1166
     have q1169 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 72026040000 4058125 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q699 _ q1169
     have q1171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49919473988 1) _ q1170
     have q1172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q727 _ q1171
     have q1173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q723 _ q1172
     have q1174 := OAI.NumberTheory.HeckeWeil.Money.payScale 625 6493 q1167 q728 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1173
     have q1175 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
     have q1176 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1168 q1174 q1175
     have q1181 := fun (q698 : ¬q5 ≤ B ^ 2 * q4) => have q788 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q5 _ q5 _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q696 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q4))) q698 :); have q789 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q788 :);
       have q790 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q787 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q789) :); have q809 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q790 q808 :);
       have q810 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q809 :); have q811 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q810 :); have q812 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q775 q786 q811 :);
       have q841 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q839 q809 q840 :); have q991 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q841 q990 :); have q992 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q991 :);
       have q993 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q992 :); have q994 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q818 q831 q993 :); have q995 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q812 q994 :);
       have q1024 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q995 q1023 :); have q1025 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q768 q1024 :); have q1064 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1056 q1063
       (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ q5 q787 q789) :); have q1066 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q790 q808 :); have q1067 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1063 q1065 q1066 :);
       have q1068 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1064 q1067 :); have q1069 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1053 q1068 :); have q1074 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q841 q990 :);
       have q1075 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000 _ _ q1062 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 _ _ q1049 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2560000 q713 _ _ _ q777))) q1073 q1074 :); have q1090 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1089 q809 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q841) :);
       have q1091 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1090 hcard :); have q1092 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1078 q1081 q1091 :);
       have q1093 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1075 q1092 :); have q1118 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1117 q991 :); have q1163 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) _ q1124 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 q17 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 1) q1118 q1162 :);
       have q1164 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1098 q1109 q1163 :); have q1177 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1164 q1176 :);
       have q1178 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1093 q1177 :); have q1179 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1069 q1178 :); have q1180 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1025 q1179 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1180 :)
     have q1182 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q697 (Classical.byContradiction q1181)
     let q1185 := q172 + q26
     have q1186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1046670872000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q67
     have q1187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1) _ q1186
     have q1188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q31 _ q1187
     have q1189 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1185 _ q1188
     have q1190 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1046670872000 4096000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1)) _ q1190
     have q1192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1) _ q1191
     have q1193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q31 _ q1192
     have q1194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1185 _ q1193
     have q1195 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000 1 (OAI.NumberTheory.HeckeWeil.Money.scale 725441903508 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1046670872000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1)) + q31 + q1185) (q32 + q1185) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1194
     have q1196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q172 _ q26 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 q171 _ q22 q17
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 q17)))
     have q1197 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1195 q1196
     have q1203 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 82700692 10000 1
     have q1204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q1203
     have q1205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1204
     have q1206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82710692 1) _ q125
     have q1207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1206
     have q1208 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1205 q1207
     let q1211 := q131 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q1212 := q130 + q1211
     have q1213 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 6931 q1212 (OAI.NumberTheory.HeckeWeil.Money.scale 82700692 1 + q122 + q1211) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 q130 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 _ _ q122 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82700692 _)))
     let q1214 := q130 + (q131 + OAI.NumberTheory.HeckeWeil.Money.scale 238640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1215 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 10000 q1212 q1214 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 q1211 _ q130 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 _ _ q131 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 119320000 _)))
     let q1218 := q131 + OAI.NumberTheory.HeckeWeil.Money.scale 119330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q1219 := q130 + q1218
     have q1220 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 10000 q1219 q1214 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 119310000 _ _ q130 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 119310000 _ _ q131 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119330000 119310000 _)))
     have q1221 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 6932 q1219 (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q122 + q1218) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 q130 _ q1218 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 _ _ q122 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82705692 _)))
     have q1223 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q1223
     have q1225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q122) _ q1224
     have q1226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1) _ q125
     have q1227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1211 _ q1226
     let q1229 := OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3
     have q1230 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 (q1229 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       (q1229 + q1211) q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q1211 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q131 _ q4 q145))
     have q1231 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 82705692 5000 1
     have q1232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3) _ q1231
     have q1233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1232
     have q1240 := fun (q1198 : q4 = q4) (q1199 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q1200 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q1201 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q3) => have q1209 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1198 :); have q1210 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1208
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q131 _ q4 q145)) q1209 :); have q1216 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1213 q1215 q1199 :);
       have q1217 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1210 q1216 :); have q1222 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1220 q1221 q1200 :);
       have q1228 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1225 q1227 q1201 :); have q1238 := (fun (q1202 : q1124 < 1) => have q1234 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1230 q1233 q1202 :);
       have q1235 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1228 q1234 :); have q1236 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1222 q1235 :); have q1237 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1217 q1236 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1237 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1238 :)
     have q1241 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1240 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q161
     have q1242 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q1124 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 q17
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 1) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q1241
     have q1243 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1189 q1197 q1242
     have q1248 := fun (q2 : ¬J * q4 ^ 2 + q5 + q6 + q7 ≤ H) => have q387 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q386 q2 :); have q388 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q387 :);
       have q683 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q369 q370 q371 q372 q388 q391 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q7 _ q7 q264
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q389) hsum) q393 q558 q682 :); have q684 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q254 _ q272 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q5 q20
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) 2) q182 q683 :); have q685 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q242 q253 q684 :); have q686 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q239 q685 :);
       have q1183 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ q18 q19 q254 _ q272 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q5 q20
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) 2) q182 q683) q1182 :); have q1184 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q252 q690 q1183 :);
       have q1244 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1184 q1243 :); have q1245 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q686 q1244 :); have q1246 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q227 q1245 :);
       have q1247 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q187 q1246 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1247 :)
     exact fun (q1 : Fin (AV.g X)) => AV.SmallSec.mono (small q1) (Classical.byContradiction q1248))
  · obtain ⟨e,he,_⟩ := exists_rep V (Classical.ofNonempty : Pad p)
    exact (hit p (Finset.mem_insert_self ..) e he).1
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q12 := B ^ 8
     let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log q12)
     let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2584188472000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q13)
     let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
     let q16 := q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q17 := OAI.NumberTheory.HeckeWeil.Money.payScale 8192000 8 (q14 + q16) (q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 65536000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log B)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 65536000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 65536000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 65536000 _)))
     have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192000 8192000 (log q12)
     have q19 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2584188472000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q18
     have q20 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1) _ q19
     have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q20
     have q22 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
     have q23 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q17 q21 q22
     have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2584073784000 114688000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 16384000 (log q12)
     have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q24
     have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1) _ q26
     let q28 := q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q27
     let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 2584073784000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q25
     let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1 + q30
     let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2584188472000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q25)
     have q33 := OAI.NumberTheory.HeckeWeil.Money.payScale 57344000 2 (q31 + q28) (q32 + q28) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q29
     have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q34
     have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q35
     have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q36
     have q38 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q33 q37
     have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 57344000 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q39
     have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q40
     have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q41
     have q43 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q38 q42 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
     let q44 := q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 114688000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q30 + q44
     have q46 := OAI.NumberTheory.HeckeWeil.Money.payScale 258418028 6931 q45 (q31 + q44) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1791095352068 _ q31 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1791095352068 _ _ q30 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1791095352068 _)))
     have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2584073784000 2584180280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q47
     have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q48
     have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q49
     let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 5168254064000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q25) + q44
     have q52 := OAI.NumberTheory.HeckeWeil.Money.payScale 258418028 10000 q45 q51 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q50
     have q53 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q46 q52 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
     have q54 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q43 q53
     have q55 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q23 q54
     have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2584446574000 2583807490000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q56
     have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q57
     have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q58
     let q60 := OAI.NumberTheory.HeckeWeil.Money.scale 2584446574000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q25
     let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q60 + q44
     have q62 := OAI.NumberTheory.HeckeWeil.Money.payScale 258380749 10000 q61 q51 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q59
     let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1 + q60 + q44
     have q64 := OAI.NumberTheory.HeckeWeil.Money.payScale 258380749 6932 q61 q63 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1791095352068 _ _ q44 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1791095352068 _ _ q60 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1791095352068 _)))
     have q65 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q62 q64 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2584180280000 266294000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q66
     have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1) _ q67
     have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q68
     let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2584180280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q25)
     let q71 := q70 + q44
     have q72 := OAI.NumberTheory.HeckeWeil.Money.payScale 14000 19021 q71 q63 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q69
     have q73 := OAI.NumberTheory.HeckeWeil.Money.payScale 14000 4096 q71 (q70 + (q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 114688000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 57344000 q44 _ q70 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 57344000 _ _ q15 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 57344000 _ _ _ _ q34)))
     have q74 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q75 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q72 q73 q74
     have q76 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q65 q75
     have q77 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
     have q78 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q79 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q78 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
     have q80 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q79 hB
     have q81 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q77 q80
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 57344000 q16 _ q70 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 57344000 _ _ q15 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 57344000 _ _ _ _ q39))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 57344000 q16 _ q70 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 57344000 q15 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 57344000 _))) q81
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2584180280000 8192000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q83
     have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1) _ q84
     let q86 := OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 57344000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q86 _ q85
     have q88 := OAI.NumberTheory.HeckeWeil.Money.payScale 8192000 1 (OAI.NumberTheory.HeckeWeil.Money.scale 1791095352068 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2584180280000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q13) + q86) (q14 + q86) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q87
     have q89 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q88 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192000 q86 _ q14 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 57344000 8192000 _)))
     have q90 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q12
     have q91 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right B) 1
     have q92 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q77 q80
     have q93 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 8 q92
     let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 2 B + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q12 + OAI.NumberTheory.HeckeWeil.Money.scale 1 E)
     have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast a)
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 E) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q12)
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 B) _ q111
     have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q12) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 E)
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 B) _ q115
     let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q12 + OAI.NumberTheory.HeckeWeil.Money.scale 1 E
     have q134 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 8
     have q135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
     have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q135
     have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 7
     have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q136 q137
     have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q134 q138
     exact fun (q1 : Nat.Primes) (q2 : q1 ∈ insert p S) (q3 : Pad q1) (q4 : IsRep V q3) (q5 : X.pts) (q6 : q5 ∈ zeros f) (q7 : Action.Smooth T.toAction q5) [q8 : NumberField ↥(Action.field T.toAction V q5)] => let q10 := (localDiff V q3 :);
       let q11 := (q10 + Nat.cast a :); have q100 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast a)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11) :);
       have q101 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10) _ q100 :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q101 :);
       have q105 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q104 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 2 q10) _ q105 :); have q107 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q106 :); have q108 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q102 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10))) q107 :);
       have q113 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Nat.cast a) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11)) _ q112 :);
       let q117 := (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Nat.cast a) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q11) :);
       have q118 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q116 :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q117 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 B + q123))
       (q117 + (OAI.NumberTheory.HeckeWeil.Money.scale 3 B + q123)) B (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q117 B (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ B (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 B))) :);
       have q132 := (fun (q94 : q11 = q11) (q95 : q12 < q11) (q96 : q10 ≤ E) (q97 : E ≤ B) (q98 : Nat.cast a ≤ B) => have q109 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q94 :);
       have q110 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q103 q108 q109 :); have q114 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q113 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q11
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q11 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)))) q95 :);
       have q119 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q10
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10))) q118 q96 :); have q120 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q114 q119 :); have q121 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q110 q120 :);
       have q122 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q118 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q117 B (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ B
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 B))) q97 :); have q126 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q117 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q104))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q102 _ B (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ B
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 B))) q98 :); have q130 := (fun (q99 : OAI.NumberTheory.HeckeWeil.Money.scale 2 B < q12) => have q125 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q124
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q117 q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q123 _ _ q12 q111)) q99 :); have q127 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q125 q126 :);
       have q128 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q122 q127 :); have q129 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q121 q128 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q129 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q130 :) :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q11 :); have q140 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q133 q139 :); have q149 := (fun
       (q9 : ¬q11 ≤ B ^ 8) => have q141 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q140 q9 :); have q142 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q141 :);
       have q143 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q132 q133 q142 (And.right (hlocal _ q2) q3) hE' ha :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q90 _
       (OAI.NumberTheory.HeckeWeil.Money.scale 2 B) _ q91 q93 q143 :); have q145 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192000 _ q70 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192000 q13 q25 _ _ q18))) q89 q144 :); have q146 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q82 q145 :);
       have q147 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q76 q146 :); have q148 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q55 q147 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q148 :) :);
       (LE.le.trans (@And.right _ _ (hit _ q2 _ q4) _ q6 q7 q8) (Classical.byContradiction q149) :))

end

set_option maxHeartbeats 4000000 in
public instance [MetricKit] [TorusKit] [SeedSmall.Theory] [Trap.Theory]
    [NNData] [Volume.Theory] : Theory where
  origin X _ _ _ F _ d S := by
    obtain ⟨J,hJ,build⟩ := cut X F d S
    obtain ⟨E,hE,vol⟩ := Volume.Theory.exists_bound X
    obtain ⟨B,hB,hJ',hE',hr⟩ := ((eventually_ge_atTop (100 : ℝ)).and
      ((eventually_ge_atTop J).and
        ((eventually_ge_atTop E).and (eventually_ge_atTop (exp (3*J)))))).exists
    refine ⟨B^20, by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log B)
                      let q3 := OAI.NumberTheory.HeckeWeil.Money.scale 2048000 (log (B ^ 20))
                      have q4 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q3 _ q2
                      have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
                        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q4
                      have q6 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2048000 (log 1))) _ q5
                      let q7 := q3 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                      have q8 := OAI.NumberTheory.HeckeWeil.Money.payScale 2048000 20 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2048000 (log 1)) + (q3 + OAI.NumberTheory.HeckeWeil.Money.scale 0
                        (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2048000 (log 1)) + q7) (log B) q6
                      have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2048000 2048000 (log (B ^ 20))
                      have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q9
                      have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
                        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q10
                      have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2048000 (log 1))) _ q11
                      have q13 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 20)
                      have q14 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q8 q12 q13
                      have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2048000 (log 1)
                      have q16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q15
                      have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q16
                      let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log (B ^ 20)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
                      have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q17
                      have q20 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ log_one
                      have q21 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.payZero 2048000 _) q20
                      have q22 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q14 q21
                      have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886323240000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                      have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q23
                      have q25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q24
                      let q26 := q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                      have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q25
                      have q28 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q26)
                        (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                        (log 1)) + q26) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q27
                      have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                      have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q29
                      have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q30
                      have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q31
                      have q33 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q28 q32
                      have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                      have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q34
                      have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q35
                      have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q36
                      have q38 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q37 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
                      let q39 := q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                      let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                        (log 1)) + q39
                      have q41 := OAI.NumberTheory.HeckeWeil.Money.payScale 188640516 6931 q40 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q39) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _
                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1307467416396 _)))
                      have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886323240000 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                      have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q42
                      have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q43
                      have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q44
                      let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3772728400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                        (log 1)) + q39
                      have q47 := OAI.NumberTheory.HeckeWeil.Money.payScale 188640516 10000 q40 q46 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q45
                      have q48 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q41 q47 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                      have q49 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q38 q48
                      have q50 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q22 q49
                      have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886595370000 1886133030000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                      have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q51
                      have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q52
                      have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q53
                      let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886595370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                        (log 1)) + q39
                      have q56 := OAI.NumberTheory.HeckeWeil.Money.payScale 188613303 10000 q55 q46 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q54
                      let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886595370000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q39
                      have q58 := OAI.NumberTheory.HeckeWeil.Money.payScale 188613303 6932 q55 q57 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ q39 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _
                        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1307467416396 _)))
                      have q59 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q56 q58 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                      have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886405160000 190210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                      have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q60
                      have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q61
                      have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q62
                      let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q39
                      have q65 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q64 q57 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q63
                      have q66 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q64 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q39 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q18 _
                        (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q29)))
                      have q67 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                      have q68 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q66 q67
                      have q69 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q59 q68
                      have q70 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
                      have q71 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                      have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q71 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
                      have q73 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q72 hB
                      have q74 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q70 q73
                      have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q34
                      have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q75
                      have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q76
                      have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log (B ^ 20))) _ q2
                      have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
                        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q78
                      have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q79
                      have q81 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q80 q74
                      have q82 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q70 q73
                      have q83 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 20 q82
                      have q84 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 20
                      have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19
                      have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q85
                      have q87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 19
                      have q88 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q86 q87
                      have q89 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q84 q88
                      have q90 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q89
                      have q98 := fun (q1 : ¬1 ≤ B ^ 20) => have q91 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q90 q1 :); have q92 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q91 :);
                        have q93 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q83 q92 :); have q94 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2048000 q7 _ _ _
                        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2048000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2048000 q3 _ _ _ q9))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2048000 _ _ q7 _ q17) q93 :);
                        have q95 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q81 q94 :); have q96 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q69 q95 :); have q97 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q50 q96 :);
                        (OAI.NumberTheory.HeckeWeil.Money.crash _ q97 :)
                      exact Classical.byContradiction q98), fun m T hT p hp hpm => ?_⟩
    have hm := p.property.two_le.trans hpm
    obtain ⟨V,_,hFV,hV,sp,f,small,tr,hrep⟩ := build p m hpm T hT
    -- Apply the arithmetic volume bound, using the same sec space and metrics
    have report := vol.twist T hFV (by omega) (by decide) (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := log (Nat.cast m)
                                                               let q3 := 1 + q2
                                                               let q4 := q3 ^ 2
                                                               let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q4)
                                                               let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 3 (log 1) + q5
                                                               let q7 := log q3
                                                               let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
                                                               let q9 := log (q4 * J)
                                                               let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q9
                                                               let q11 := q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log J)
                                                               let q12 := q8 + q11
                                                               have q13 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q6 + q12) (q6 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q7 + q11)) q7
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _)))
                                                               have q14 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q6 _ q12 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q5 _ _ _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 2))
                                                               have q15 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                                                               let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log q4)
                                                               let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 3 (log 1) + q16
                                                               have q18 := OAI.NumberTheory.HeckeWeil.Money.payZero 2 (q17 + q12)
                                                               have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 2 (log 1)
                                                               have q20 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q19
                                                               let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 5 (log 1) + q16
                                                               have q22 := OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q17 q21 q12 (log 1) q20
                                                               have q23 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q18 q22 q15
                                                               have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log J)
                                                               have q25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q24
                                                               have q26 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q10 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J)) q11 q8 (log J) q25
                                                               have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q26
                                                               have q28 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q21 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q5 q16 _ _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q27
                                                               let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q9
                                                               have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q10 q29 (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J)) q9 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
                                                               have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q30
                                                               have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5 (log 1) + q5) _ q31
                                                               have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 117355692 10000 1
                                                               let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2
                                                               have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q38
                                                               let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                               have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q40
                                                               have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q2
                                                               have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1) _ q43
                                                               have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q44
                                                               have q46 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q42 q45
                                                               let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q39
                                                               let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q3
                                                               let q50 := q49 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                               let q51 := q48 + q50
                                                               have q52 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 6931 q51 (OAI.NumberTheory.HeckeWeil.Money.scale 117355692 1 + q39 + q50) 1
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ q39 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117355692 _)))
                                                               let q53 := q48 + (q49 + OAI.NumberTheory.HeckeWeil.Money.scale 338640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                               have q54 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 10000 q51 q53 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 q50 _ q48 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 _ _ q49 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 169320000 _)))
                                                               let q57 := q49 + OAI.NumberTheory.HeckeWeil.Money.scale 169330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                               let q58 := q48 + q57
                                                               have q59 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 10000 q58 q53 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q48 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q49 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169330000 169310000 _)))
                                                               have q60 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 6932 q58 (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + q39 + q57) 1
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 q48 _ q57 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 _ _ q39 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117365692 _)))
                                                               have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q3
                                                               have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q63
                                                               let q65 := OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2
                                                               have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q64
                                                               have q67 := OAI.NumberTheory.HeckeWeil.Money.payZero 10000 (q65 + q41)
                                                               have q74 := fun (q33 : q3 = q3) (q34 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
                                                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q35 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
                                                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q36 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q2) =>
                                                                 have q47 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q46 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q41 _ _ q3
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q3))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q33) :);
                                                                 have q55 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q52 q54 q34 :); have q56 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q47 q55 :);
                                                                 have q61 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q59 q60 q35 :); have q62 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q50 q57 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q49 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 10000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q50 q2 q44) q36 :); have q72 := (fun (q37 : q3 ≤ 0) =>
                                                                 have q68 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q66 q67 q37 :); have q69 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q62 q68 :);
                                                                 have q70 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q61 q69 :); have q71 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q56 q70 :);
                                                                 (OAI.NumberTheory.HeckeWeil.Money.crash _ q71 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q72 :)
                                                               have q75 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                               have q76 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                               have q77 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
                                                               have q78 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q76 q77
                                                               have q79 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q78 hm
                                                               have q80 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q75 q79
                                                               have q81 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q74
                                                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q80
                                                               have q82 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q81
                                                               have q83 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hJ
                                                               have q84 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q82 q83
                                                               have q85 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q84
                                                               have q86 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q28 q32 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q85)
                                                               have q87 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q23 q86
                                                               have q88 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q14 q87
                                                               have q89 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hJ
                                                               have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 1 (log 1)
                                                               have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q90
                                                               let q92 := q29 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J)
                                                               have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q8 + q92) _ q91
                                                               have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q24
                                                               let q95 := q29 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log J)
                                                               have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q92 q95 q8 (log J) q94
                                                               let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 4 (log 1) + q5
                                                               have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ q96
                                                               have q99 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q93 q98 q89
                                                               have q100 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr J)
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q3 _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q76) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 1)))
                                                               have q101 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm J q4
                                                               have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q100 q101
                                                               have q103 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q102
                                                               have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log J)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
                                                               have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q11 q95 q8 q9 q107
                                                               have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q12 (q8 + q95) q97 q9 q108
                                                               have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q91
                                                               have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 48045692 10000 1
                                                               have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q117
                                                               let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                               have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q118
                                                               have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48055692 1) _ q43
                                                               have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q121
                                                               have q123 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q120 q122
                                                               let q125 := q49 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                               let q126 := q48 + q125
                                                               let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + q39
                                                               have q128 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 q126 (q127 + q125) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 q48 _ _ _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ q39 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                               let q129 := q48 + (q49 + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                               have q130 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 q126 q129 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 q125 _ q48 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ q49 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _)))
                                                               let q133 := q49 + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                               let q134 := q48 + q133
                                                               have q135 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 q134 q129 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q48 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q49 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                                               have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 1
                                                               have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q136
                                                               have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q137
                                                               have q139 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 q134 (q127 + q133) 1 q138
                                                               have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                               have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ q141
                                                               have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q127 _ q142
                                                               have q150 := fun (q112 : q3 = q3) (q113 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
                                                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q114 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
                                                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q115 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q2) =>
                                                                 have q124 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q123 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q119 _ _ q3
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q49 _ q3 q63)) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q112) :);
                                                                 have q131 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q128 q130 q113 :); have q132 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q124 q131 :);
                                                                 have q140 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q135 q139 q114 :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q143
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q127 _ q125 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q39 _ _ q2 q43)) q115 :); have q148 := (fun
                                                                 (q116 : q3 < 1) => have q145 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q144 (@OAI.NumberTheory.HeckeWeil.Money.payLt 9999 _ _ _ q3 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q119 q125 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q49 _ q3 q63))
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q119 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ q117)) q116) :);
                                                                 have q146 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q140 q145 :); have q147 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q132 q146 :);
                                                                 (OAI.NumberTheory.HeckeWeil.Money.crash _ q147 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q148 :)
                                                               have q151 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q150
                                                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q80
                                                               have q152 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _
                                                                 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q151
                                                               have q153 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q6 _ q12 _
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q5 _ q19)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q12 _ q6 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q8 _ q11 q7
                                                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q7))) q152
                                                               have q157 := fun (q1 : ¬1 ≤ J * q3 ^ 2) => have q104 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q103 q1 :);
                                                                 have q105 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q104 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q84 q105 :);
                                                                 have q111 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q109 q110 q106 :); have q154 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q111 q153 :);
                                                                 have q155 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q99 q154 :); have q156 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q88 q155 :);
                                                                 (OAI.NumberTheory.HeckeWeil.Money.crash _ q156 :)
                                                               exact Classical.byContradiction q157))
      sp small tr
    have hh := report.height
    rw [Set.ncard_eq_toFinset_card _ report.finite, ← nsmul_eq_mul,
      ← Finset.sum_const] at hh
    obtain ⟨u,hu,hheight⟩ := Finset.exists_le_of_sum_le
      (report.finite.toFinset_nonempty.mpr report.nonempty) hh
    rw [Set.Finite.mem_toFinset] at hu
    -- Use the orbit field
    let L := T.field V u
    have smooth := report.smooth hu
    haveI : NumberField L := smooth.numberField_field V
    -- The representative-pad different bound gives a bound at all places
    -- over each requested prime since it also holds for conjugate roots
    have diff (q) (hq : q ∈ insert p S) (e : Pad q) : localDiff L e ≤ J := by
      obtain ⟨e',x,_,he,hx,heq,_⟩ := T.exists_rep_localDiff hFV smooth e
      have hz := report.orbit hu hx
      exact heq.ge.trans (hrep q hq e' he x hz (report.smooth hz))
    -- Final accounting: absorb the costs into the fixed coefficient
    have cost := report.cost hu
    simp only [mul_one,Nat.cast_pow,Nat.cast_one,log_pow] at cost hheight
    (suffices q0 : Nat.cast m ^ OfNat.ofNat (nat_lit 2) * AV.height X u ≤ B ^ OfNat.ofNat (nat_lit 8) * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ^ OfNat.ofNat (nat_lit 2) → ∃ (u : X.pts) (L : Amb)
       (x : NumberField ↥L), F ≤ L ∧ Action.Defined T.toAction L u ∧ PV.Rat X.toPV alg u ∧ Nat.cast m ^ OfNat.ofNat (nat_lit 2) * AV.height X u ≤ B ^ OfNat.ofNat (nat_lit 20) * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ^ OfNat.ofNat
       (nat_lit 2) ∧ log (Nat.cast (finrank ℚ ↥L)) ≤ B ^ OfNat.ofNat (nat_lit 20) * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ∧ adelicCost ↥L ≤ B ^ OfNat.ofNat (nat_lit 20) * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ^ OfNat.ofNat
       (nat_lit 2) ∧ Unram (↥L) p ∧ ∀ q ∈ S, ∀ (e : Pad q), localDiff L e ≤ B ^ OfNat.ofNat (nat_lit 20) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q2 := log (Nat.cast m)
        let q3 := 1 + q2
        let q4 := log q3
        have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 364598 q4
        let q6 := log (B ^ 8)
        let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q6
        have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ q5
        let q9 := q3 ^ 2
        let q10 := log (q9 * B ^ 8)
        let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q10
        let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 32768 (log B) + q11
        have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q8
        let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 182299 (log q2)
        let q15 := log q9
        let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 182299 q15
        let q17 := q14 + q16
        let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 546897 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 360502 (log 1) + q17
        have q19 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q13
        let q20 := log (AV.height X u * Nat.cast m ^ 2)
        let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q20
        let q22 := J * q9
        let q23 := log q22
        let q24 := q21 + OAI.NumberTheory.HeckeWeil.Money.scale 178203 q23
        let q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q2
        let q26 := log q25
        let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 182299 q26
        let q28 := q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 178203 (log J) + q27)
        let q29 := q22 + 1
        let q30 := q29 + q25
        let q31 := q30 * E
        let q32 := log q31
        let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q32
        let q34 := log q30
        let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 182299 q34
        let q36 := q33 + q35
        let q37 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log E)
        let q38 := q28 + (q36 + (q37 + (OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
        have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q19
        let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
        let q41 := q40 + q7
        let q42 := q41 + q12
        let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 364598 q4 + q7
        have q44 := OAI.NumberTheory.HeckeWeil.Money.payScale 182299 2 (q18 + q42 + q38) (q18 + (q43 + q12) + q38) q4 q39
        have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 546897 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 360502 (log 1)) _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 182299 q16 _ q14 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 182299 182299 q15))
        have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _ q45
        have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q46
        have q48 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q47 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q15 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 2))
        let q49 := q14 + OAI.NumberTheory.HeckeWeil.Money.scale 364598 q15
        let q50 := OAI.NumberTheory.HeckeWeil.Money.scale 546897 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 360502 (log 1) + q49
        have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 32768 _ q12 q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32768 _ _ q11 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 32768 _)))
        have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q51
        let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
        let q54 := q53 + q11
        let q55 := q41 + q54
        have q56 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096 8 (q50 + q55 + q38) (q50 + q42 + q38) (log B) q52
        have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q41 _ q54 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q7 _ q40 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q6)))
        have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q57
        have q59 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
        have q60 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q56 q58 q59
        have q61 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q48 q60
        have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 360502 360502 (log 1)
        have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 546897 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q62
        have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q63
        let q65 := q40 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 q6 + q54
        have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q65 _ q64
        have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q66
        have q68 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
        have q69 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 360502 _) q67 q68
        have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 489553 57344 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1)) _ q70
        have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q71
        have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q65 _ q72
        let q74 := q28 + (q36 + (q37 + (OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
        have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q73
        let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 489553 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1) + q49
        let q77 := q76 + q65
        let q78 := OAI.NumberTheory.HeckeWeil.Money.scale 546897 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1) + q49 + q65
        have q79 := OAI.NumberTheory.HeckeWeil.Money.payScale 28672 2 (q77 + q74) (q78 + q74) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q75
        have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 28672 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
        have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q80
        have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q37 _ q81
        have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q82
        have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q83
        have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ q84
        have q86 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q79 q85
        have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 28672 28672 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
        have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q87
        have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q37 _ q88
        have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q89
        have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q90
        have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q91
        have q93 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q92 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
        have q94 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q69 q93
        have q95 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q61 q94
        have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q32
        have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _ q96
        let q98 := q37 + (OAI.NumberTheory.HeckeWeil.Money.scale 57344 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q98 _ q97
        have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q99
        have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q100
        have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 182299 4096 q34
        let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q32
        have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q103 _ q102
        have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q98 _ q104
        have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q105
        have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q106
        have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 (log E)
        have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 57344 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q108
        let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 186395 q34
        let q111 := q103 + q110
        have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q109
        have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q112
        have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q113
        have q115 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q107 q114
        have q116 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q3 1) (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN B 4)
        have q117 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast m) 2
        have q118 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
        have q119 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
        have q120 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q118 q119
        have q121 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (Nat.cast m) 1
        have q122 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q120 q121
        have q123 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q117 q122
        have q124 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (AV.height X u)
        have q125 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q123 q124
        have q126 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast m ^ 2) (AV.height X u)
        have q127 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q125 q126
        have q128 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 8
        have q129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
        have q130 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q129
        have q131 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 7
        have q132 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q130 q131
        have q133 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q128 q132
        have q134 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q3 2
        have q135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q134 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q119) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 1))
        have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q133 q135
        have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (B ^ 8) q9
        have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q136 q137
        have q139 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q127 q138
        have q143 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast m) 2
        have q144 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q143 q122
        have q145 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q144 q124
        have q146 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q145 q126
        have q147 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q119 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
        have q148 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr J) q135
        have q149 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q148 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
        have q150 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q149 q147
        have q151 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr E) q150
        have q152 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm E q30
        have q153 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q151 q152
        have q154 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q146 q153
        have q155 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q154 hheight
        have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 489553 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1)) _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ q14 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 360502 4096 q15))
        have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q160
        let q162 := OAI.NumberTheory.HeckeWeil.Money.scale 8192 (log E)
        let q163 := q111 + (q162 + (OAI.NumberTheory.HeckeWeil.Money.scale 57344 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        let q164 := q28 + q163
        have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q161
        have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q41 _ q54 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q7 _ q40 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q6)))
        have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q166
        have q168 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q165 q167
        have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 489553 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004
          (log 1) + (q14 + OAI.NumberTheory.HeckeWeil.Money.scale 360502 q15)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q54 _ q41 q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q11 _ q53 q10
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q10)))
        have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q169
        have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 117355692 10000 1
        let q177 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2
        have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q176
        let q179 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3
        let q180 := q179 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q178
        have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q2
        have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1) _ q182
        have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q183
        have q185 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q181 q184
        let q187 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q177
        let q188 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q3
        let q189 := q188 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q190 := q187 + q189
        have q191 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 6931 q190 (OAI.NumberTheory.HeckeWeil.Money.scale 117355692 1 + q177 + q189) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117355692 _)))
        let q192 := q187 + (q188 + OAI.NumberTheory.HeckeWeil.Money.scale 338640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        have q193 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 10000 q190 q192 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 q189 _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 _ _ q188 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 169320000 _)))
        let q196 := q188 + OAI.NumberTheory.HeckeWeil.Money.scale 169330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q197 := q187 + q196
        have q198 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 10000 q197 q192 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q188 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169330000 169310000 _)))
        have q199 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 6932 q197 (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + q177 + q196) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 q187 _ q196 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117365692 _)))
        have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q3
        have q203 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q202
        let q204 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2
        let q205 := OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + q204
        have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q180 q189 q205 q3 q203
        have q207 := OAI.NumberTheory.HeckeWeil.Money.payZero 10000 (q205 + q180)
        have q214 := fun (q171 : q3 = q3) (q172 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
          (q173 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q174 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q2) => have q186 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q185 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q180 _ _ q3
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q179 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q3))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q171) :);
          have q194 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q191 q193 q172 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q186 q194 :);
          have q200 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q198 q199 q173 :); have q201 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q189 q196 _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q188 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 10000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q189 q2 q183) q174 :); have q212 := (fun
          (q175 : q3 ≤ 0) => have q208 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q206 q207 q175 :); have q209 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q201 q208 :);
          have q210 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q200 q209 :); have q211 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q195 q210 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q211 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q212 :)
        have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
        have q216 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q119 q118
        have q217 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q216 hm
        have q218 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q215 q217
        have q219 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q214 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q218
        have q220 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q219
        have q221 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
        have q222 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
        have q223 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q222 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
        have q224 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q223 hB
        have q225 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q221 q224
        have q226 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 8 q225
        have q227 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q220 q226
        have q228 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q227
        have q229 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q168 q170 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q228)
        have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 178203 (log J)
        have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q231
        have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight 178203 (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J) + q27) (OAI.NumberTheory.HeckeWeil.Money.scale 178203 (log J) + q27) q24 (log J) q232
        have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q233
        let q235 := OAI.NumberTheory.HeckeWeil.Money.scale 8192 q10
        let q236 := q41 + (q53 + q235)
        let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 489553 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1) + q17 + q236
        have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q234
        have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 489553 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1)) _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 178203 q16 _ q14 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 182299 178203 q15))
        have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q239
        have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q240
        have q242 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q238 q241
        have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J) + q27) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 178203 _ _ q21 q23
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 178203 178203 q23))
        have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q243
        have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q244
        have q246 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hJ
        have q247 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q246 q220
        have q248 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q247
        have q249 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q242 q245 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q248)
        have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 182299 q26
        have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J)) _ q250
        let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 356406 q23
        let q253 := q21 + q252
        have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q253 _ q251
        have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q254
        have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q255
        have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 489553 182299 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1)) _ q257
        have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q258
        have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q259
        let q261 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26
        let q262 := q253 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J) + q261)
        let q263 := q262 + q163
        have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q260
        have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 182299 182299 (log q2)
        have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q265
        have q267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 671852 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1)) _ q266
        have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q267
        have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q268
        have q270 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q264 q269
        let q276 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + q177
        let q277 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q25 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q278 := q276 + q277
        let q279 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q25
        let q280 := q279 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q281 := q276 + q280
        have q282 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 1 q278 q281 q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ q25
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q25)))
        have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 1
        have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q284
        have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q280 _ q285
        let q287 := q187 + q280
        have q288 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 q287 q281 1 q286
        let q289 := q187 + (q279 + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        have q290 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 q287 q289 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 q280 _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ q279 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _)))
        let q293 := q279 + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q294 := q187 + q293
        have q295 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 q294 q289 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q279 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
        have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q279 _ q297
        have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q276 _ q298
        have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q25
        have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q301
        let q303 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + q204
        have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q303 _ q302
        have q305 := OAI.NumberTheory.HeckeWeil.Money.payZero 5000 (q303 + q277)
        have q312 := fun (q271 : OAI.NumberTheory.HeckeWeil.Money.scale 1 q25 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q2) (q272 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q273 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q274 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q2) => have q283 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ q2
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q177 q204 _ q2 q182))) q282 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q271) :);
          have q291 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q288 q290 q272 :); have q292 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q283 q291 :); have q296 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q295
          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 q294 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 q187 q276 q293 _ q285)) q273 :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q299
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q276 _ q280 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q177 q204 _ q2 q182)) q274 :); have q310 := (fun (q275 : q25 ≤ 0) =>
          have q306 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q304 q305 q275 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q300 q306 :);
          have q308 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q296 q307 :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q292 q308 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q309 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q310 :)
        have q313 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q2
        have q314 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q312 q313 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q218
        have q315 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q314
        have q316 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q315
        have q317 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q256 q270 q316
        have q318 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 538705 133147 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q319 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1)) _ q318
        let q320 := OAI.NumberTheory.HeckeWeil.Money.scale 364598 (log q2) + q16
        have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q320 _ q319
        have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q321
        have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q322
        let q324 := OAI.NumberTheory.HeckeWeil.Money.scale 538705 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004 (log 1) + q320 + q236
        let q325 := q324 + q263
        have q326 := OAI.NumberTheory.HeckeWeil.Money.payScale 7 19021 q325 (OAI.NumberTheory.HeckeWeil.Money.scale 671852 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 721004
          (log 1) + q320 + q236 + q263) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q323
        have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 57344 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q80
        have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q162 _ q327
        have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q328
        have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q262 _ q329
        have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q324 _ q330
        let q332 := q111 + (q162 + (OAI.NumberTheory.HeckeWeil.Money.scale 57344 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        let q333 := q262 + q332
        have q334 := OAI.NumberTheory.HeckeWeil.Money.payScale 7 4096 q325 (q324 + q333) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q331
        have q335 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
        have q336 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q326 q334 q335
        have q337 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q317 q336
        have q338 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q249 q337
        have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 542801 178203 (log 1)
        have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 538705 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q341
        have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q320 _ q342
        have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q343
        have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q333 _ q344
        let q346 := OAI.NumberTheory.HeckeWeil.Money.scale 538705 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 542801 (log 1) + q320
        let q347 := q346 + q236
        have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q347 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178203 q262 _ q332 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 178203 _ _ q253 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178203 _ _ q261 _ q231)))
        have q349 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hJ
        have q350 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q345 q348 q349
        have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q87
        have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q162 _ q351
        have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q352
        let q354 := OAI.NumberTheory.HeckeWeil.Money.scale 178203 (log J) + q261
        let q355 := q253 + q354
        have q356 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ q353
        have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q347 _ q356
        have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q346 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 28672 _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 28672 q53 _ q235 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 28672 _)))
        let q359 := q162 + (OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q360 := q111 + q359
        have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q355 + q360) _ q358
        have q362 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q221 q224
        have q363 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q357 q361 q362
        have q364 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q350 q363
        have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ q253 q354 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ q21 q252 q20
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q20)))
        let q366 := q346 + (q41 + (OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log B) + q235))
        have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q366 _ q365
        let q368 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q20
        let q369 := q368 + q252 + q354
        have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q369 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q111 _ q359 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q103 q33 q110 q32 q96))
        have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q366 _ q370
        have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q10
        have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log B)) _ q374
        have q376 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q375
        have q377 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q346 _ q376
        let q378 := q33 + q110 + q359
        have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q369 + q378) _ q377
        have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q378 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ q253 q354 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q368 q21 q252 q20
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q20)))
        let q381 := OAI.NumberTheory.HeckeWeil.Money.scale 28672 (log B) + q11
        let q382 := q41 + q381
        have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q346 + q382) _ q380
        have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 538705 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 542801 (log 1) + q17) _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 182299 q41 _ q381 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 182299 q40 _ q7 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 182299 q4)))
        let q388 := q355 + q378
        have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q388 _ q387
        have q392 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q2
        have q397 := fun (q390 : 0 < q25) => have q395 := (fun (q391 : q2 ≤ 0) => have q393 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q392 q391 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q393 q390 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q395 :)
        have q398 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q397 q314
        have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
        have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q403
        let q405 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q405 _ q404
        have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
        have q408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q405 _ q407
        have q409 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q406 q408
        let q411 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q3
        let q412 := q411 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q413 := q187 + q412
        have q414 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q413 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q177 + q412) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q187 _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
        have q415 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q413 (q187 + (q411 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q412 _ q187 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q411 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
        have q418 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q413 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q177 + q412) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q187 _ q412 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
        have q425 := fun (q399 : q3 = q3) (q400 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
          (q401 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
          have q410 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q409 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q405 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q399) :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q414 q415 q400 :);
          have q417 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q410 q416 :); have q419 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q415 q418 q401 :); have q423 := (fun (q402 : q3 ≤ q2) =>
          have q420 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q405 q412 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q411 _ q3
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) q408 q402 :); have q421 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q419 q420 :); have q422 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q417 q421 :);
          (OAI.NumberTheory.HeckeWeil.Money.crash _ q422 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q423 :)
        have q426 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q425 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
        have q427 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q398 q426
        have q428 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 182299 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 182299 _ q346 q382 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 182299 q17 q320 _ _ q266))) q389 q427
        have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 360502 182299 (log 1)
        have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 538705 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q429
        have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q430
        have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 182299 q4 + q7 + q381) _ q431
        have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q388 _ q432
        let q434 := OAI.NumberTheory.HeckeWeil.Money.scale 538705 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 360502 (log 1) + q17
        have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q434 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 182299 _ q43 q381 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 182299 _ _ q7 q4
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 182299 182299 q4)))
        have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q388 _ q435
        have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 48045692 10000 1
        have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q442
        let q444 := q179 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q444 _ q443
        have q446 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48055692 1) _ q182
        have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q444 _ q446
        have q448 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q445 q447
        let q450 := q188 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q451 := q187 + q450
        let q452 := q187 + (q188 + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        have q453 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 q451 q452 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ q188 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _)))
        let q456 := q188 + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q457 := q187 + q456
        have q458 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 q457 q452 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q188 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
        have q465 := fun (q437 : q3 = q3) (q438 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
          (q439 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q440 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q2) => have q449 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q448 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q444 _ q276 q3
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q179 q188 _ q3 q202)) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q437) :); have q454 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 q187 q276 _ _ q285)) q453 q438 :); have q455 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q449 q454 :);
          have q459 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q458 (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 q457 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 q187 q276 q456 _ q285)) q439 :);
          have q463 := (fun (q441 : q3 ≤ 1) => have q460 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q450 q456 q276 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q188 _ q297)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q276 q303 q450 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q177 q204 _ q2 q182)) q440)
          (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ q3 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q444 q450 q303 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q179 q188 _ q3 q202))
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q303 _ q444 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q204 _ q442)) q441) :); have q461 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q459 q460 :);
          have q462 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q455 q461 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q462 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q463 :)
        have q466 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q465 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q218
        have q467 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q466
        have q468 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q433 q436 q467
        have q469 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q428 q468
        have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 182299 356406 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q471 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 360502 (log 1)) _ q470
        have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q471
        let q473 := q43 + q381
        have q474 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q473 _ q472
        let q475 := q24 + q354
        let q476 := q475 + q378
        have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q476 _ q474
        let q478 := OAI.NumberTheory.HeckeWeil.Money.scale 182299 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 360502 (log 1) + q17 + q473
        let q479 := q434 + q473
        have q480 := OAI.NumberTheory.HeckeWeil.Money.payScale 178203 2 (q478 + q476) (q479 + q476) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q477
        have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 178203 _ q252 q21 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 178203 178203 q23))
        have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q378 _ q481
        have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q479 _ q482
        have q484 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q480 q483
        have q485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178203 _ _ q359 q34 (@OAI.NumberTheory.HeckeWeil.Money.payRight 178203 q110 _ q33 q34
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 186395 178203 q34)))
        have q486 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q478 _ q485
        let q490 := q15 + q6
        let q492 := q34 + log E
        let q503 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q23
        have q504 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 163840000 (log B)
        let q505 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q6
        have q506 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q505 _ q504
        let q507 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q10
        let q508 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q20
        let q509 := q507 + q508
        have q510 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q509 _ q506
        let q511 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q15
        let q512 := OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 5375321720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q511)
        have q513 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q512 _ q510
        let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q23
        let q515 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q32
        let q516 := q514 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log J) + q515)
        let q517 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q34 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log E)
        let q518 := q517 + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q519 := q516 + q518
        have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _ q513
        let q521 := q505 + q53
        let q522 := q521 + q509
        have q523 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 8 (q512 + q522 + q519) (q512 + (q505 + OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log B) + q509) + q519) (log B) q520
        have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q512 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q521 _ q509 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q505 _ q53 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q6)))
        have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _ q524
        have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5375075960000 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q527
        have q529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1) _ q528
        let q530 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q6
        let q531 := q530 + q53
        let q532 := q531 + q509
        have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q532 _ q529
        let q534 := q516 + (q517 + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q534 _ q533
        let q536 := OAI.NumberTheory.HeckeWeil.Money.scale 5375075960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q511
        let q537 := OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1 + q536
        let q538 := q537 + q532
        let q539 := q512 + q532
        have q540 := OAI.NumberTheory.HeckeWeil.Money.payScale 122880000 2 (q538 + q534) (q539 + q534) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q535
        have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
        have q542 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q541
        have q543 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q542
        have q544 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q516 _ q543
        have q545 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q539 _ q544
        have q546 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q540 q545
        have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880000 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
        have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q547
        have q549 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q548
        have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q516 _ q549
        have q551 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q538 _ q550
        have q553 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q32
        have q554 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log J)) _ q553
        have q555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q554
        have q556 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q517 + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q555
        have q557 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q538 _ q556
        have q558 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q34
        have q559 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log E)) _ q558
        have q560 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q559
        let q561 := q514 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log J) + q103)
        have q562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ q560
        have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q538 _ q562
        have q564 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log E)
        let q565 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q34
        have q566 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q565 _ q564
        have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q566
        have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ q567
        have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q538 _ q568
        have q570 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q563 q569
        have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q15
        have q576 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5375075960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q575
        have q577 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1) _ q576
        have q578 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q522 _ q577
        let q579 := q565 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)
        let q580 := q579 + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q581 := q561 + q580
        have q582 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q581 _ q578
        have q583 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q6
        have q584 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q53 _ q583
        have q585 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q509 _ q584
        have q586 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q585
        have q587 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q581 _ q586
        have q588 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q582 q587
        let q589 := OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 5375075960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q15)
        have q590 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q589 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q509 _ q521 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q507 _ q508 q10
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q10)))
        have q591 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q581 _ q590
        let q593 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q10
        let q594 := q593 + q508
        let q595 := q521 + q594
        let q596 := q589 + q595
        have q597 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q596 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q561 q580 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q514 _ q23
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q23)))
        have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log J)
        have q599 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q598
        let q600 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q23
        have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q600 _ q599
        have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q580 _ q601
        have q603 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q596 _ q602
        have q604 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q603 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q596 _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q589 q537 q595 q15 q577))
        let q607 := q600 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J) + q103)
        let q608 := q607 + q580
        have q609 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q608 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3725607094756 _ q537 q595 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3725607094756 _ _ q536 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3725607094756 _)))
        let q610 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q536 + q595 + q608
        have q611 := OAI.NumberTheory.HeckeWeil.Money.payScale 537528076 6931 q610 (q537 + q595 + q608) 1 q609
        have q612 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5375075960000 5375280760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q613 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q612
        have q614 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q613
        have q615 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q614
        have q616 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q608 _ q615
        let q617 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 10750356720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q511) + q595 + q608
        have q618 := OAI.NumberTheory.HeckeWeil.Money.payScale 537528076 10000 q610 q617 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q616
        have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5375851390000 5374505330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q621 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q620
        have q622 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q621
        have q623 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q622
        have q624 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q608 _ q623
        let q625 := OAI.NumberTheory.HeckeWeil.Money.scale 5375851390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q511
        let q626 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q625 + q595 + q608
        have q627 := OAI.NumberTheory.HeckeWeil.Money.payScale 537450533 10000 q626 q617 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q624
        have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3725607094756 1
        have q629 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q625 _ q628
        have q630 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q629
        have q631 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q608 _ q630
        let q632 := OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1 + q625 + q595 + q608
        have q633 := OAI.NumberTheory.HeckeWeil.Money.payScale 537450533 6932 q626 q632 1 q631
        have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5375280760000 570630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q638
        have q640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1) _ q639
        have q641 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q640
        have q642 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q608 _ q641
        let q643 := OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 5375280760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q511)
        let q644 := q643 + q595
        let q645 := q644 + q608
        have q646 := OAI.NumberTheory.HeckeWeil.Money.payScale 30000 19021 q645 q632 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q642
        have q647 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q644 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 q580 _ q607 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ q579 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ q541)))
        have q648 := OAI.NumberTheory.HeckeWeil.Money.payScale 30000 4096 q645 (q644 + (q607 + (q579 + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q647
        have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q547
        have q651 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q579 _ q650
        have q652 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q607 _ q651
        have q653 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q644 _ q652
        have q654 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 122880000 (log B)
        have q655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q505 _ q654
        have q656 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q594 _ q655
        have q657 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q643 _ q656
        let q658 := q579 + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q659 := q607 + q658
        have q660 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q659 _ q657
        have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q20
        have q663 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q593 _ q662
        let q664 := q505 + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log B)
        have q665 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q664 _ q663
        have q666 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q643 _ q665
        have q667 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q659 _ q666
        let q668 := q593 + q368
        let q669 := q643 + (q664 + q668)
        have q670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q669 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q607 _ q658 q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q600 q32
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q103 q515 _ q32 q553)))
        have q674 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880000 20480000 (log B)
        have q675 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q505 _ q674
        have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q668 _ q675
        have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q643 _ q676
        let q678 := q600 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J) + q515)
        let q679 := q678 + (q565 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q679 _ q677
        have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q10
        have q683 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q368 _ q682
        let q684 := q505 + OAI.NumberTheory.HeckeWeil.Money.scale 143360000 (log B)
        have q685 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q684 _ q683
        have q686 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q643 _ q685
        have q687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q679 _ q686
        have q688 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q507 _ q662
        have q689 := OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 (q507 + q368) q509 q684 q20 q688
        have q690 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q643 _ q689
        have q691 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q679 _ q690
        have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5375280760000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q695 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q694
        have q696 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3725607094756 1) _ q695
        let q697 := q684 + q509
        have q698 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q697 _ q696
        let q699 := q678 + q518
        have q700 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q699 _ q698
        let q701 := q643 + q697
        let q702 := q512 + q697
        have q703 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 2 (q701 + q699) (q702 + q699) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q700
        have q704 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q678 _ q518 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q600 q514 _ q23
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q23)))
        have q705 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q703 q704
        have q707 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q516 _ q518 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q514 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q515 _ q598)))
        have q708 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 143360000 20480000 (log B)
        have q709 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q505 _ q708
        have q710 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q509 _ q709
        have q711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q512 _ q710
        have q712 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _ q711
        have q720 := fun (q487 : q23 = log J + q15) (q488 : q10 < q20) (q489 : q10 = q490) (q491 : q32 = q492) (q493 : log E ≤ log B) (q494 : log J ≤ log B) (q495 : q20 ≤ q32) (q496 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B) (q497 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q498 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (q499 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
          (q500 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q501 : q6 = OAI.NumberTheory.HeckeWeil.Money.scale 8 (log B)) =>
          have q526 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q523 q525 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q501) :); have q552 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q546 q551
          (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q498) :); have q571 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q491 :); have q572 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q557 q570 q571 :);
          have q573 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q552 q572 :); have q574 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q526 q573 :); have q592 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q588 q591
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q489) :); have q605 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q597 q604 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q23 _ q487) :);
          have q606 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q592 q605 :); have q619 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q611 q618 q500 :);
          have q634 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q627 q633 q499 :); have q635 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q619 q634 :);
          have q636 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q606 q635 :); have q637 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q574 q636 :);
          have q649 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q646 q648 q497 :); have q661 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q653 q660 q496 :);
          have q671 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q667 q670 q495 :); have q672 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q661 q671 :);
          have q673 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q649 q672 :); have q681 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q669 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q658 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q579 _ _ q566))) q680 q493 :);
          have q692 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q687 q691 q488 :); have q693 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q681 q692 :);
          have q713 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q707 q712 q494 :); have q718 := (fun (q502 : q34 ≤ q503) => have q706 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q679 _ q34 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q518 _ q678 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q517 _ _ q34 q559))) q705 q502 :);
          have q714 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q706 q713 :); have q715 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q693 q714 :); have q716 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q673 q715 :);
          have q717 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q637 q716 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q717 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q718 :)
        have q721 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hE
        have q722 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q721 hE'
        have q723 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q246 hJ'
        have q724 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
        have q727 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 182299 q36 _ q359 q34 (@OAI.NumberTheory.HeckeWeil.Money.payRight 182299 q35 _ q33 q34
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 182299 182299 q34)))
        have q728 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q478 _ q727
        have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 182299 364598 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q730 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 360502 (log 1)) _ q729
        have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q730
        have q732 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q473 _ q731
        let q733 := q36 + q359
        let q734 := q475 + q733
        have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q734 _ q732
        let q736 := q18 + q473
        have q737 := OAI.NumberTheory.HeckeWeil.Money.payScale 182299 2 (q478 + q734) (q736 + q734) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q735
        have q738 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q733 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 182299 q354 _ q24 q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 182299 q261 q27 _ q26 q250))
        have q739 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q736 _ q738
        have q740 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q737 q739
        have q741 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q30
        have q749 := fun (q742 : 0 < q31) (q743 : 0 ≤ E) => have q747 := (fun (q744 : q30 ≤ 0) => have q745 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q744 q743 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q745 q742 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q747 :)
        have q750 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
        have q751 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q750 hE
        let q759 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q22
        let q761 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q25
        have q762 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27732 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q759 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q29))
        let q763 := q761 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q30 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        have q764 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q763 _ q762
        let q765 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q29
        have q766 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q765 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q22)
        have q767 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27732 1) _ q766
        have q768 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q763 _ q767
        have q769 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q768 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q763 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27732 4 _)))
        have q772 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q30)
        have q773 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q761 _ q772
        let q774 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q22
        have q775 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27736 1 + (q774 + q765)) _ q773
        have q776 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27736 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q765 _ q774 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q29))
        let q777 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q30
        let q778 := q777 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q779 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q761 + q778) _ q776
        have q780 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q779 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q761 _ q778 q25
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q25)))
        let q783 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q29
        let q784 := q774 + q783
        let q785 := OAI.NumberTheory.HeckeWeil.Money.scale 12 1 + q784
        let q786 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q25
        let q787 := q786 + q778
        let q788 := q785 + q787
        have q789 := OAI.NumberTheory.HeckeWeil.Money.payScale 4 6931 q788 (OAI.NumberTheory.HeckeWeil.Money.scale 27736 1 + q784 + q787) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 12 27724 _)))
        have q790 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q785 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40000 q778 _ q786 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40000 _ _ q777 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40000 40000 _)))
        have q791 := OAI.NumberTheory.HeckeWeil.Money.payScale 4 10000 q788 (q785 + (q786 + (q777 + OAI.NumberTheory.HeckeWeil.Money.scale 80000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q790
        let q795 := OAI.NumberTheory.HeckeWeil.Money.scale 27740 1 + q784 + q787
        have q796 := OAI.NumberTheory.HeckeWeil.Money.payScale 4 6932 q788 q795 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27728 q785 _ q787 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27728 _ _ q784 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 12 27728 _)))
        let q798 := OAI.NumberTheory.HeckeWeil.Money.scale 27732 1 + q784
        have q799 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 4 (q798 + q787) q795 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8 _ _ q787 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8 _ _ q784 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27732 8 _)))
        have q800 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q798 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q778 _ q786 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q777 _ _ q30
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q30)))
        let q803 := OAI.NumberTheory.HeckeWeil.Money.scale 27732 1 + (q759 + q783)
        let q804 := q786 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q30 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        have q805 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (q803 + q804) (q798 + q804) q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q798 _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ q784 _ q22
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q759 q774 q783 q22 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q22))))
        have q806 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q30)
        have q807 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q786 _ q806
        have q808 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q803 _ q807
        let q810 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q30 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q811 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (q803 + (q761 + q810)) (q803 + (q786 + q810)) q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q803 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q761 q786 _ q25
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q25)))
        have q812 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q803 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q810 _ q761 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q30
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q30)))
        have q819 := fun (q753 : q29 = q29) (q754 : q30 = q30) (q755 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
          (q756 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q757 : OAI.NumberTheory.HeckeWeil.Money.scale 4 1 < q30)
          (q758 : q759 < q30) => have q770 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q753 :); have q771 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q764 q769 q770 :);
          have q781 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q754 :); have q782 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q775 q780 q781 :);
          have q792 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q789 q791 q755 :); have q793 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q782 q792 :);
          have q794 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q771 q793 :); have q797 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q791 q796 q756 :);
          have q801 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q799 q800 q757 :); have q802 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q797 q801 :);
          have q809 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q805 q808 q758 :); have q817 := (fun (q760 : q761 < q30) => have q813 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q811 q812 q760 :);
          have q814 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q809 q813 :); have q815 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q802 q814 :); have q816 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q794 q815 :);
          (OAI.NumberTheory.HeckeWeil.Money.crash _ q816 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q817 :)
        have q820 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q29
        have q821 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q30
        have q828 := fun (q822 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < q34) (q823 : 0 < q30) => have q826 := (fun
          (q824 : q30 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 1) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q30 q34 q741 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) 2) q823 q824) q822 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q826 :)
        have q844 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q4
        let q845 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q15
        have q846 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q845 _ q844
        let q847 := q530 + OAI.NumberTheory.HeckeWeil.Money.scale 327680000 (log B)
        have q848 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q847 _ q846
        have q849 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q848
        let q850 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q20
        let q851 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q32
        let q852 := q593 + (q850 + q851)
        let q853 := q852 + (q579 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q854 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q853 _ q849
        let q855 := q845 + q40
        let q856 := q845 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q4
        have q857 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) + (q855 + q847) + q853)
          (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
          (log 1)) + (q856 + q847) + q853) q4 q854
        have q858 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q855 _ q847 q15
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q845 _ q40 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q15)))
        have q859 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q853 _ q858
        have q861 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 327680000 (log B)
        have q862 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q530 _ q861
        let q863 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q15 + q40
        have q864 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q863 _ q862
        have q865 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q864
        have q866 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q853 _ q865
        have q867 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 8 (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) + (q863 + q531) + q853)
          (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
          (log 1)) + (q863 + q847) + q853) (log B) q866
        have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q531 _ q863 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q530 _ q53 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q6)))
        have q869 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q853 _ q868
        have q871 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 40960000 (log 1)
        have q872 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q871
        have q873 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1) _ q872
        let q874 := q863 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q6 + q53)
        have q875 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q874 _ q873
        have q876 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q853 _ q875
        have q880 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12068687640000 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q881 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1)) _ q880
        have q882 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1) _ q881
        have q883 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q874 _ q882
        let q884 := q852 + (q579 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q885 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q884 _ q883
        let q886 := OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12068687640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q874
        let q887 := OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q874
        have q888 := OAI.NumberTheory.HeckeWeil.Money.payScale 286720000 2 (q886 + q884) (q887 + q884) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q885
        have q889 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
        have q890 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q889
        have q891 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q579 _ q890
        have q892 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q852 _ q891
        have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q887 _ q892
        have q894 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q888 q893
        have q895 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
        have q896 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q895
        have q897 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q579 _ q896
        have q898 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q852 _ q897
        have q899 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q886 _ q898
        have q901 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q579 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q593 q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q103 q851 q850 q32
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q32)))
        have q902 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q886 _ q901
        have q903 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q34
        have q904 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)) _ q903
        have q905 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q904
        let q906 := q850 + q103
        let q907 := q593 + q906
        have q908 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q907 _ q905
        have q909 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q886 _ q908
        have q910 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log E)
        let q911 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q34
        have q912 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q911 _ q910
        have q913 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q912
        have q914 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q907 _ q913
        have q915 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q886 _ q914
        have q916 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q909 q915
        have q920 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q531 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q845 _ q40 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q15))
        have q921 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12068687640000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1))) _ q920
        let q922 := q911 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)
        let q923 := q922 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q924 := q907 + q923
        have q925 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q924 _ q921
        have q926 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12068687640000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q531 _ q863 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q530 _ q53 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q6)))
        have q927 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q924 _ q926
        have q928 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q925 q927
        let q929 := q855 + q531
        let q930 := OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12068687640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q929
        have q931 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q930 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q907 _ q923 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q593 _ q906 q10
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q10)))
        have q933 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8365091297044 1
        have q934 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12068687640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) _ q933
        have q935 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q929 _ q934
        let q936 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q10
        let q937 := q936 + q906
        let q938 := q937 + q923
        have q939 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q938 _ q935
        let q940 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12068687640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q929 + q938
        have q941 := OAI.NumberTheory.HeckeWeil.Money.payScale 1206909724 6931 q940 (q930 + q938) 1 q939
        have q942 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12068687640000 12069097240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q943 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1)) _ q942
        have q944 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q943
        have q945 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q929 _ q944
        have q946 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q938 _ q945
        let q947 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 24137784880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q929 + q938
        have q948 := OAI.NumberTheory.HeckeWeil.Money.payScale 1206909724 10000 q940 q947 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q946
        have q953 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12070428710000 12067356170000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q954 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1)) _ q953
        have q955 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q954
        have q956 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q929 _ q955
        have q957 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q938 _ q956
        let q958 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12070428710000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q929 + q938
        have q959 := OAI.NumberTheory.HeckeWeil.Money.payScale 1206735617 10000 q958 q947 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q957
        let q960 := OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12070428710000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q929 + q938
        have q961 := OAI.NumberTheory.HeckeWeil.Money.payScale 1206735617 6932 q958 q960 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8365091297044 _ _ q938 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8365091297044 _ _ q929 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8365091297044 _ _ _ _ q933)))
        have q963 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12069097240000 1331470000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q964 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1)) _ q963
        have q965 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1) _ q964
        have q966 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q929 _ q965
        have q967 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q938 _ q966
        let q968 := OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069097240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q929
        let q969 := q968 + q938
        have q970 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 19021 q969 q960 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q967
        have q971 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q968 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q923 _ q937 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ q922 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ _ _ q889)))
        have q972 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 4096 q969 (q968 + (q937 + (q922 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q971
        have q975 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q895
        have q976 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q922 _ q975
        have q977 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q937 _ q976
        have q978 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q968 _ q977
        have q979 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069097240000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q531 _ q855 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q53 _ q530 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 _)))
        let q980 := q922 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        have q981 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q937 + q980) _ q979
        have q983 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q20
        have q984 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q983
        have q985 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q936 _ q984
        have q986 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q980 _ q985
        let q987 := q530 + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log B)
        let q988 := q855 + q987
        let q989 := OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069097240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000
          (log 1)) + q988
        have q990 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q989 _ q986
        have q991 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q32
        have q992 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q368 _ q991
        have q993 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q936 _ q992
        have q994 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q980 _ q993
        have q995 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q989 _ q994
        have q999 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q10
        have q1000 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q368 + q851) _ q999
        have q1001 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q980 _ q1000
        have q1002 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q989 _ q1001
        have q1003 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q989 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q852 q980 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q593 q20
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q368 q850 q851 q20 q983)))
        have q1005 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q989 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q980 q852 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q922 _ q34
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q565 q911 _ q34 q903)))
        have q1006 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12069097240000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q1007 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1)) _ q1006
        have q1008 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1) _ q1007
        have q1009 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q988 _ q1008
        let q1010 := q852 + (q565 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q1011 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1010 _ q1009
        have q1012 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q989 + q1010) (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069179160000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log 1)) + q988 + q1010) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1011
        have q1013 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880000 40960000 (log 1)
        have q1014 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12069179160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1013
        have q1015 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1) _ q1014
        have q1016 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q988 _ q1015
        have q1017 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1010 _ q1016
        have q1018 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1012 q1017
        have q1021 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 (log 1)
        have q1022 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12069179160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1021
        have q1023 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1) _ q1022
        have q1024 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q988 _ q1023
        have q1025 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1010 _ q1024
        have q1026 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12069179160000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q1027 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q1026
        have q1028 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1) _ q1027
        have q1029 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q988 _ q1028
        have q1030 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1010 _ q1029
        have q1031 := OAI.NumberTheory.HeckeWeil.Money.payScale 81920000 1 (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069179160000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) + q988 + q1010)
          (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
          (log 1)) + q988 + q1010) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1030
        have q1032 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1031 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ _ q1010 q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q988 _ _ q4
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 q855 q856 q987 q4 q846)))
        have q1034 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q565 _ q910
        have q1035 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q1034
        have q1036 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q852 _ q1035
        have q1037 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) + (q856 + q987)) _ q1036
        have q1038 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 40960000 (log B)
        have q1039 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q530 _ q1038
        have q1040 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q856 _ q1039
        have q1041 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8365091297044 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 12069261080000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q1040
        have q1042 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q853 _ q1041
        have q1050 := fun (q829 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q4) (q830 : q10 < q20) (q831 : q10 = q490) (q832 : q32 = q492) (q833 : log E ≤ log B)
          (q834 : q20 ≤ q32) (q835 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B) (q836 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q837 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
          (q838 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
          (q839 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q840 : log 1 = 0)
          (q841 : q6 = OAI.NumberTheory.HeckeWeil.Money.scale 8 (log B)) (q842 : q15 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q4) => have q860 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q857 q859
          (@OAI.NumberTheory.HeckeWeil.Money.flipEq q15 _ q842) :); have q870 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q867 q869 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q841) :);
          have q877 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 40960000 _) q876 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q840) :);
          have q878 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q870 q877 :); have q879 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q860 q878 :); have q900 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q894 q899
          (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q837) :); have q917 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q832 :); have q918 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q902 q916 q917 :);
          have q919 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q900 q918 :); have q932 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q928 q931 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q831) :);
          have q949 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q941 q948 q839 :); have q950 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q932 q949 :);
          have q951 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q919 q950 :); have q952 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q879 q951 :);
          have q962 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q959 q961 q838 :); have q973 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q970 q972 q836 :);
          have q974 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q962 q973 :); have q982 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q978 q981 q835 :);
          have q996 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q990 q995 q834 :); have q997 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q982 q996 :);
          have q998 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q974 q997 :); have q1004 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1002 q1003 q830 :);
          have q1033 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1025 q1032 q829 :); have q1043 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1037 q1042 q833 :);
          have q1044 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1033 q1043 :); have q1048 := (fun (q843 : q34 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) =>
          have q1019 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1005 q1018 q843 :); have q1020 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1004 q1019 :);
          have q1045 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1020 q1044 :); have q1046 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q998 q1045 :); have q1047 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q952 q1046 :);
          (OAI.NumberTheory.HeckeWeil.Money.crash _ q1047 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1048 :)
        have q1056 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 82700692 10000 1
        have q1057 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q1056
        let q1058 := q179 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q1059 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1058 _ q1057
        have q1060 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82710692 1) _ q182
        have q1061 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1058 _ q1060
        have q1062 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1059 q1061
        let q1065 := q188 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q1066 := q187 + q1065
        have q1067 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 6931 q1066 (OAI.NumberTheory.HeckeWeil.Money.scale 82700692 1 + q177 + q1065) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 q187 _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82700692 _)))
        let q1068 := q187 + (q188 + OAI.NumberTheory.HeckeWeil.Money.scale 238640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        have q1069 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 10000 q1066 q1068 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 q1065 _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 _ _ q188 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 119320000 _)))
        let q1072 := q188 + OAI.NumberTheory.HeckeWeil.Money.scale 119330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q1073 := q187 + q1072
        have q1074 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 10000 q1073 q1068 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 119310000 _ _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 119310000 _ _ q188 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119330000 119310000 _)))
        let q1075 := OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q177
        have q1076 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 6932 q1073 (q1075 + q1072) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 q187 _ q1072 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 _ _ q177 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82705692 _)))
        have q1078 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q1079 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q188 _ q1078
        have q1080 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1075 _ q1079
        have q1081 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1) _ q182
        have q1082 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1065 _ q1081
        let q1084 := OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q204
        have q1085 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 (q1084 + q1058) (q1084 + q1065) q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1058 q1065 _ q3
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q179 q188 _ q3 q202))
        have q1086 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 82705692 5000 1
        have q1087 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q204 _ q1086
        have q1088 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1058 _ q1087
        have q1095 := fun (q1051 : q3 = q3) (q1052 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
          (q1053 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q1054 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q2) => have q1063 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1051 :); have q1064 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1062
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1058 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q179 q188 _ q3 q202)) q1063 :);
          have q1070 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1067 q1069 q1052 :); have q1071 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1064 q1070 :);
          have q1077 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1074 q1076 q1053 :); have q1083 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1080 q1082 q1054 :); have q1093 := (fun (q1055 : q411 < 1) =>
          have q1089 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1085 q1088 q1055 :); have q1090 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1083 q1089 :);
          have q1091 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1077 q1090 :); have q1092 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1071 q1091 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1092 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1093 :)
        have q1096 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1095 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q218
        have q1097 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q411 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q3 q4
          (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) 1) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q1096
        have q1106 := fun (q1100 : q503 < q34) (q1101 : 0 < q30) => have q1104 := (fun (q1102 : q30 ≤ q759) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q30 q34 q741 _ q759 q503
          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q22 q23 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q22) 2) q1101 q1102) q1100 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1104 :)
        have q1111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q736 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q733 q28 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q359 q36 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q37 q162 _ _ q108)))
        have q1112 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 28672 4096 (log B)
        have q1113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q1112
        have q1114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q1113
        have q1115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q1114
        have q1116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q1115
        have q1117 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1111 q1116 q722
        have q1123 := fun (q1 : ¬Nat.cast m ^ 2 * AV.height X u ≤ B ^ 8 * q3 ^ 2) => have q140 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q139 q1 :); have q141 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q140 :);
          have q142 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q116 q141 :); have q156 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q142 q155 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q156 :);
          have q158 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q157 :); have q159 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q101 q115 q158 :); have q230 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q159 q229 :);
          have q339 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q230 q338 :); have q340 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q95 q339 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q142 q155 :);
          have q373 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q367 q371 q372 :); have q384 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q379 q383 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q227 q141) :);
          have q385 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q373 q384 :); have q386 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q364 q385 :); have q725 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q720 q248
          (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q227 q141) q228 q157 q722 q723 q372 q362 q335 q724 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
          (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8) :); have q726 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q484 q486 q725 :); have q752 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q749 q156 q751 :);
          have q1098 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1050 q1097
          (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q227 q141) q228 q157 q722 q372 q362 q335 q724 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one
          (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 2) :); have q1099 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q828 q1098 q752 :);
          have q1107 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1106 q725 q752 :);
          have q1108 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q819 q820 q821 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q1099 q1107 :);
          have q1109 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q741 _ q761 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q25 q26 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q25) 2) q752 q1108 :);
          have q1110 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q728 q740 q1109 :); have q1118 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1110 q1117 :);
          have q1119 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q726 q1118 :); have q1120 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q469 q1119 :); have q1121 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q386 q1120 :);
          have q1122 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q340 q1121 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1122 :)
        exact q0 (Classical.byContradiction q1123)); intro ht)
    (suffices q0 : adelicCost ↥L ≤ B ^ OfNat.ofNat (nat_lit 20) * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ^ OfNat.ofNat (nat_lit 2) → ∃ (u : X.pts) (L : Amb)
       (x : NumberField ↥L), F ≤ L ∧ Action.Defined T.toAction L u ∧ PV.Rat X.toPV alg u ∧ Nat.cast m ^ OfNat.ofNat (nat_lit 2) * AV.height X u ≤ B ^ OfNat.ofNat (nat_lit 20) * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ^ OfNat.ofNat
       (nat_lit 2) ∧ log (Nat.cast (finrank ℚ ↥L)) ≤ B ^ OfNat.ofNat (nat_lit 20) * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ∧ adelicCost ↥L ≤ B ^ OfNat.ofNat (nat_lit 20) * (OfNat.ofNat (nat_lit 1) + log (Nat.cast m)) ^ OfNat.ofNat
       (nat_lit 2) ∧ Unram (↥L) p ∧ ∀ q ∈ S, ∀ (e : Pad q), localDiff L e ≤ B ^ OfNat.ofNat (nat_lit 20) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q2 := log (Nat.cast m)
        let q3 := 1 + q2
        let q4 := adelicCost ↥V
        let q5 := q3 ^ 2
        let q6 := J * q5
        let q7 := q4 + q6
        let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 16 q6
        have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q7)
        let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q4
        have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q9
        let q12 := AV.height X u * Nat.cast m ^ 2
        let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q12
        let q14 := q7 + q12
        let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q14
        let q16 := q13 + q15
        let q17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q2
        let q18 := q17 ^ 2
        let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q18
        let q20 := q14 + q18
        let q21 := q19 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q20
        let q22 := q16 + q21
        have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q11
        let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
        have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 16 4 q6)
        let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q4
        have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q25
        have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q27
        have q29 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q22 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q10 _ _ q4
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q4))) q28
        have q30 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)
        have q31 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q23 q29 q30
        let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 20 q6
        have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q26 + (q32 + q24)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q16 q21 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ q15 q13 q14
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q14)))
        let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14
        have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q12)
        have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q35
        let q37 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q7
        let q38 := q26 + (q32 + q37)
        have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q36
        have q40 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q26 q7
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q24 _ q32 q7 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q7)))) q39
        have q41 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
        have q42 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q41
        have q43 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q40 q42
        have q44 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q31 q43
        let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q12
        let q46 := q45 + q34
        have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q19 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q20))
        have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q47
        have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q14)
        let q50 := q45 + q15
        let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q20
        have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q46 q50 (q19 + q51) q14 q49
        have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q52
        have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q18)
        have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ q54
        have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q55
        have q57 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q53 q56
        have q58 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q20
        have q59 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q58
        have q60 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q57 q59
        let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q18
        let q62 := q50 + (q61 + q51)
        have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q10 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q32 _ q37 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20 4 q6)))
        have q64 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q3 2
        have q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q64 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 1))
        have q66 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr J) q65
        have q67 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q66
        have q68 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q67 hV
        have q69 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q38 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q10 q26 _ q4
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q4))) q63 q68
        have q70 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q60 q69
        have q71 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q44 q70
        have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8 _ _ q10 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8 _ _ q37 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24 8 q6)))
        have q73 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hJ
        have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 117355692 10000 1
        let q80 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2
        have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q80 _ q79
        let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q81
        have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q2
        have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1) _ q84
        have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q85
        have q87 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q83 q86
        let q89 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q80
        let q90 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q3
        let q91 := q90 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q92 := q89 + q91
        have q93 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 6931 q92 (OAI.NumberTheory.HeckeWeil.Money.scale 117355692 1 + q80 + q91) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ q80 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117355692 _)))
        let q94 := q89 + (q90 + OAI.NumberTheory.HeckeWeil.Money.scale 338640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        have q95 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 10000 q92 q94 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 q91 _ q89 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 _ _ q90 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 169320000 _)))
        let q98 := q90 + OAI.NumberTheory.HeckeWeil.Money.scale 169330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q99 := q89 + q98
        have q100 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 10000 q99 q94 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q89 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q90 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169330000 169310000 _)))
        have q101 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 6932 q99 (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + q80 + q98) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 q89 _ q98 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 _ _ q80 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117365692 _)))
        have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q3
        have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q104
        let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2
        have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q105
        have q108 := OAI.NumberTheory.HeckeWeil.Money.payZero 10000 (q106 + q82)
        have q115 := fun (q74 : q3 = q3) (q75 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
          (q76 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q77 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q2) =>
          have q88 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q87 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q82 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q3
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q3))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q74) :); have q96 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q93 q95 q75 :);
          have q97 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q88 q96 :); have q102 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q100 q101 q76 :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q91 q98 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q90 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 10000 _)))
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q91 q2 q85) q77 :); have q113 := (fun (q78 : q3 ≤ 0) => have q109 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q108 q78 :);
          have q110 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q103 q109 :); have q111 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q102 q110 :); have q112 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q97 q111 :);
          (OAI.NumberTheory.HeckeWeil.Money.crash _ q112 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q113 :)
        have q116 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
        have q117 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
        have q118 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
        have q119 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q117 q118
        have q120 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q119 hm
        have q121 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q116 q120
        have q122 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q115 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q121
        have q123 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q122
        have q124 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q73 q123
        have q125 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 8 _) q72 q124
        have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 16 _ _ q10 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 16 q8 _ q37 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 16 16 q6)))
        let q127 := q10 + (q8 + q37)
        have q128 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 8 (q127 + q62) (q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 32 q6 + q37) + q62) q6 q126
        have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q127 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q50 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q51 _ q61 q20
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q20)))
        let q131 := log q6
        let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 3 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q131
        let q133 := log q20
        let q136 := OAI.NumberTheory.HeckeWeil.Money.scale 8 q6
        have q140 := fun (q130 : q132 < q133) (q134 : 0 < q20) => have q138 := (fun (q135 : q20 ≤ q136) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q20 q133
          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q20) _ q136 q132 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q6 q131 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) 3) q134 q135) q130 :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q138 :)
        let q142 := q5 * B ^ 20
        let q143 := log q142
        let q144 := q20 * E
        let q145 := log q144
        let q147 := log q5
        let q148 := log J + q147
        let q150 := log (B ^ 20)
        let q151 := q147 + q150
        let q153 := q133 + log E
        have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000 (log B)
        let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q143
        have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q163
        let q166 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q150
        have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q166 _ q165
        let q168 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q147
        let q169 := OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16551805800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q168)
        have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q167
        let q171 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q131
        let q172 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q145
        let q173 := q171 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log J) + q172)
        let q174 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q133 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log E)
        let q175 := q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q176 := q173 + q175
        have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q176 _ q170
        let q178 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
        let q179 := q178 + q164
        let q180 := q166 + q179
        have q181 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 20 (q169 + q180 + q176) (q169 + (q166 + (OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log B) + q164)) + q176) (log B) q177
        have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q176 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q180 _ q169 q150 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q166 _ q179 q150
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q150)))
        have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16551068520000 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q184
        have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1) _ q185
        let q187 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q150
        let q188 := q187 + q179
        have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q188 _ q186
        let q190 := q173 + (q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q190 _ q189
        let q192 := OAI.NumberTheory.HeckeWeil.Money.scale 16551068520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q168
        let q193 := OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1 + q192
        let q194 := q193 + q188
        let q195 := q169 + q188
        have q196 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2 (q194 + q190) (q195 + q190) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q191
        have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
        have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q197
        have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q198
        have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q199
        have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ q200
        have q202 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q196 q201
        have q203 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
        have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q203
        have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q204
        have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q205
        have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q206
        have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q145
        have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log J)) _ q209
        have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q171 _ q210
        have q212 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q211
        have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q212
        have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q133
        have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log E)) _ q214
        have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q215
        let q217 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q145
        let q218 := q171 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log J) + q217)
        have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q218 _ q216
        have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q219
        have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log E)
        let q222 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q133
        have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q222 _ q221
        have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q223
        have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q218 _ q224
        have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q225
        have q227 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q220 q226
        have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q147
        have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 16551068520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q232
        have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1) _ q233
        have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q234
        let q236 := q222 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)
        let q237 := q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q238 := q218 + q237
        have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q235
        have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q150
        have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q179 _ q240
        have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q193 _ q241
        have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q242
        have q244 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q239 q243
        let q245 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q147
        let q246 := OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16551068520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q245)
        have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q179 _ q166 q143 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q164 _ q178 q143
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q143)))
        have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q247
        let q250 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q143
        let q251 := q166 + (q178 + q250)
        let q252 := q246 + q251
        have q253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q218 q237 q131 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q171 _ q131
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q131)))
        have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (log J)
        have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q217 _ q254
        let q256 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q131
        have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q256 _ q255
        have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q257
        have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q258
        have q260 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q259 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q252 _ _ q147 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q246 q193 q251 q147 q234))
        let q263 := q256 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J) + q217)
        let q264 := q263 + q237
        have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11472014015916 _ q193 q251 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11472014015916 _ _ q192 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11472014015916 _)))
        let q266 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q192 + q251 + q264
        have q267 := OAI.NumberTheory.HeckeWeil.Money.payScale 1655174436 6931 q266 (q193 + q251 + q264) 1 q265
        have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16551068520000 16551744360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q268
        have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q269
        have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q270
        have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q271
        let q273 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 33102812880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q168) + q251 + q264
        have q274 := OAI.NumberTheory.HeckeWeil.Money.payScale 1655174436 10000 q266 q273 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q272
        have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16553456250000 16549356630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q279
        have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q280
        have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q281
        have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q282
        let q284 := OAI.NumberTheory.HeckeWeil.Money.scale 16553456250000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q168
        let q285 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q284 + q251 + q264
        have q286 := OAI.NumberTheory.HeckeWeil.Money.payScale 1654935663 10000 q285 q273 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q283
        have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11472014015916 1
        have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q284 _ q287
        have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q288
        have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q289
        let q291 := OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1 + q284 + q251 + q264
        have q292 := OAI.NumberTheory.HeckeWeil.Money.payScale 1654935663 6932 q285 q291 1 q290
        have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16551744360000 1711890000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q294
        have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1) _ q295
        have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q296
        have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q297
        let q299 := OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16551744360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q168)
        let q300 := q299 + q251
        let q301 := q300 + q264
        have q302 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 19021 q301 q291 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q298
        have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q300 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q237 _ q263 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q236 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ _ q197)))
        have q304 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 4096 q301 (q300 + (q263 + (q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q303
        have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q203
        have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q306
        have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ q307
        have q309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q300 _ q308
        have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q299 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q166 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 q178 _ q250 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 _)))
        have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q263 + (q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q310
        have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 20480000 (log B)
        have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ q315
        have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q166 _ q316
        have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q299 _ q317
        let q319 := q222 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log E) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q320 := q263 + q319
        have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q320 _ q318
        have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q143
        have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 389120000 (log B)) _ q323
        have q325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q166 _ q324
        have q326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q299 _ q325
        have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q320 _ q326
        let q328 := q166 + (OAI.NumberTheory.HeckeWeil.Money.scale 389120000 (log B) + q164)
        let q329 := q299 + q328
        have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q329 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q263 _ q319 q145 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q256 q145
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q217 q172 _ q145 q209)))
        have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16551744360000 61440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q333
        have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11472014015916 1) _ q334
        have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q328 _ q335
        let q337 := q256 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log J) + q172)
        let q338 := q337 + q175
        have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q338 _ q336
        let q340 := q169 + q328
        have q341 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 3 (q329 + q338) (q340 + q338) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q339
        have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q340 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q337 _ q175 q131 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q256 q171 _ q131
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q131)))
        have q343 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q341 q342
        have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q340 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q173 _ q175 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q171 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q172 _ q254)))
        have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 389120000 20480000 (log B)
        have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q346
        have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q166 _ q347
        have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q348
        have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q176 _ q349
        have q358 := fun (q141 : q143 ≤ q145) (q146 : q131 = q148) (q149 : q143 = q151) (q152 : q145 = q153) (q154 : log E ≤ log B) (q155 : log J ≤ log B) (q156 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B)
          (q157 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q158 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
          (q159 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
          (q160 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q161 : q150 = OAI.NumberTheory.HeckeWeil.Money.scale 20 (log B)) =>
          have q183 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q181 q182 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q161) :); have q208 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q202 q207
          (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q158) :); have q228 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q152 :); have q229 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q213 q227 q228 :);
          have q230 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q208 q229 :); have q231 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q183 q230 :); have q249 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q248
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q149) :); have q261 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q146 :); have q262 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q253 q260 q261 :);
          have q275 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q267 q274 q160 :); have q276 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q262 q275 :);
          have q277 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q249 q276 :); have q278 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q231 q277 :);
          have q293 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q286 q292 q159 :); have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q302 q304 q157 :);
          have q312 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q309 q311 q156 :); have q313 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q305 q312 :);
          have q314 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q293 q313 :); have q322 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q263 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q236 _ _ q223))) q321 q154 :);
          have q331 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q327 q330 q141 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q322 q331 :);
          have q351 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q345 q350 q155 :); have q356 := (fun (q162 : q133 ≤ q132) => have q344 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q329 q133 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q175 q319 _ q133 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q174 _ _ q133 q215))) q343 q162 :);
          have q352 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q344 q351 :); have q353 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q332 q352 :); have q354 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q314 q353 :);
          have q355 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q278 q354 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q355 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q356 :)
        have q359 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q142
        have q360 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q144
        have q361 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
        have q362 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
        have q363 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q362 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
        have q364 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q363 hB
        have q365 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q361 q364
        have q366 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 20 q365
        have q367 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q123 q366
        let q369 := adelicCost ↥(Action.field T.toAction V u)
        have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q142
        let q373 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q144
        have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q373 _ q372
        have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q369) _ q374
        have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q369
        have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q142 + q373) _ q376
        have q385 := fun (q368 : q142 < q369) (q370 : q369 ≤ q144) => have q378 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q375 q377 q368 :); have q379 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q377
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q144 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q373 _ _ q144 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q144))) q370 :); have q383 := (fun (q371 : q144 < q142) =>
          have q380 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q144 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q373 _ _ q144
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q144))) q375 q371 :); have q381 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q379 q380 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q378 q381 :);
          (OAI.NumberTheory.HeckeWeil.Money.crash _ q382 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q383 :)
        have q386 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q369
        have q387 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 20
        have q388 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19
        have q389 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q388
        have q390 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 19
        have q391 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q389 q390
        have q392 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q387 q391
        have q393 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q392 q65
        have q394 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (B ^ 20) q5
        have q395 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q393 q394
        have q396 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q386 q395
        have q399 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast m) 2
        have q400 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q118 q117
        have q401 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (Nat.cast m) 1
        have q402 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q400 q401
        have q403 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q399 q402
        have q404 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (AV.height X u)
        have q405 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q403 q404
        have q406 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast m ^ 2) (AV.height X u)
        have q407 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q405 q406
        have q408 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q66
        have q409 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q408 q407
        have q410 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast 2 * log (Nat.cast m)) 2
        have q411 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q117 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
        have q412 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q411 q117
        have q413 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q17 1
        have q414 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q412 q413
        have q415 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q410 q414
        have q416 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q409 q415
        have q417 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr E) q416
        have q418 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm E q20
        have q419 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q417 q418
        have q420 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q386 q419
        have q421 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q420 cost
        have q424 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q124
        have q425 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q367
        have q426 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q3 1) (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN B 10)
        have q430 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hE
        have q431 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q430 hE'
        have q432 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q73 hJ'
        have q433 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q361 q364
        have q434 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
        have q435 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
        have q444 := fun (q437 : 0 < q144) (q438 : 0 ≤ E) => have q442 := (fun (q439 : q20 ≤ 0) => have q440 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q439 q438 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q440 q437 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q442 :)
        have q445 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
        have q446 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q445 hE
        let q451 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q20
        have q452 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (q127 + (q50 + (q19 + q451))) (q127 + (q50 + (q61 + q451))) q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q127 q18
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q50 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q19 q61 _ q18 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q18))))
        have q453 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q127 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q50 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q451 _ q19 q20
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q20)))
        let q455 := log q18
        let q456 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q455
        have q462 := fun (q454 : q456 < q133) (q457 : 0 < q20) => have q460 := (fun (q458 : q20 ≤ q19) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q20 q133
          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q20) _ q19 q456 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q18 q455 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18) 2) q457 q458) q454 :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q460 :)
        let q466 := log q2
        let q467 := log q3
        let q469 := log q17
        have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1009518 q467
        let q484 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q150
        have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q483
        let q486 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q143
        let q487 := OAI.NumberTheory.HeckeWeil.Money.scale 81920 (log B) + q486
        have q488 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q487 _ q485
        let q489 := OAI.NumberTheory.HeckeWeil.Money.scale 1009518 q466
        let q490 := OAI.NumberTheory.HeckeWeil.Money.scale 504759 q147
        let q491 := q489 + q490
        let q492 := OAI.NumberTheory.HeckeWeil.Money.scale 2019036 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1) + q491
        have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q492 _ q488
        let q494 := OAI.NumberTheory.HeckeWeil.Money.scale 500663 q131
        let q495 := q494 + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log J)
        let q496 := OAI.NumberTheory.HeckeWeil.Money.scale 1009518 q469
        let q497 := q495 + (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 504759 q455)
        let q498 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 q145
        let q499 := OAI.NumberTheory.HeckeWeil.Money.scale 504759 q133
        let q500 := q498 + q499
        let q501 := OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log E)
        let q502 := q500 + (q501 + (OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        let q503 := q497 + q502
        have q504 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q503 _ q493
        let q505 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q467 + q484
        let q506 := q505 + q487
        let q507 := OAI.NumberTheory.HeckeWeil.Money.scale 1009518 q467 + q484
        have q508 := OAI.NumberTheory.HeckeWeil.Money.payScale 504759 2 (q492 + q506 + q503) (q492 + (q507 + q487) + q503) q467 q504
        have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2019036 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1)) _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 504759 q490 _ q489 q147 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 504759 504759 q147))
        have q510 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q506 _ q509
        have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q503 _ q510
        let q513 := q489 + OAI.NumberTheory.HeckeWeil.Money.scale 1009518 q147
        let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 2019036 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1) + q513
        have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920 _ q487 q505 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920 q178 _ q486 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920 _)))
        have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q503 _ q515
        let q517 := q178 + q486
        let q518 := q505 + q517
        have q519 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096 20 (q514 + q518 + q503) (q514 + q506 + q503) (log B) q516
        have q520 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q505 _ q517 q150 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q484 _ _ q150
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q150)))
        have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q503 _ q520
        have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q502 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 504759 _ _ q495 q455 (@OAI.NumberTheory.HeckeWeil.Money.payRight 504759 _ _ q496 q455
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 504759 q455)))
        let q525 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q467 + OAI.NumberTheory.HeckeWeil.Money.scale 8192 q150 + q517
        let q526 := q514 + q525
        have q527 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q524
        have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1009518 1009518 q469
        let q529 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q455
        have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q529 _ q528
        have q531 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q495 _ q530
        have q532 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q502 _ q531
        have q533 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q532
        let q534 := q496 + q529
        let q535 := q495 + q534
        let q536 := OAI.NumberTheory.HeckeWeil.Money.scale 2019036 q469 + q529
        let q537 := q495 + q536
        let q538 := q537 + q502
        have q539 := OAI.NumberTheory.HeckeWeil.Money.payScale 504759 2 (q526 + (q535 + q502)) (q526 + q538) q469 q533
        have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 500663 500663 (log 1)
        have q542 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2019036 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q541
        have q543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q513 _ q542
        have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q525 _ q543
        have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q538 _ q544
        have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1863388 155648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q550 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1)) _ q549
        have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q513 _ q550
        have q552 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q525 _ q551
        let q553 := q537 + (q500 + (q501 + (OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))
        have q554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q553 _ q552
        let q555 := OAI.NumberTheory.HeckeWeil.Money.scale 1863388 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1) + q513
        let q556 := q555 + q525
        let q557 := OAI.NumberTheory.HeckeWeil.Money.scale 2019036 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1) + q513 + q525
        have q558 := OAI.NumberTheory.HeckeWeil.Money.payScale 77824 2 (q556 + q553) (q557 + q553) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q554
        have q559 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 77824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
        have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q559
        have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q501 _ q560
        have q562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q500 _ q561
        have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q562
        have q564 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q557 _ q563
        have q565 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q558 q564
        have q566 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 77824 77824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
        have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q566
        have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q501 _ q567
        have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q500 _ q568
        have q570 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q569
        have q571 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q556 _ q570
        have q573 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096 q145
        have q574 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q499 _ q573
        let q575 := q501 + (OAI.NumberTheory.HeckeWeil.Money.scale 155648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        have q576 := OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 (q217 + q499) q500 q575 q145 q574
        have q577 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q576
        have q578 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q556 _ q577
        have q579 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q575 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q499 _ q217 q133 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 504759 4096 q133))
        have q580 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q579
        have q581 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q556 _ q580
        have q582 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 (log E)
        have q583 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 155648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q582
        let q584 := OAI.NumberTheory.HeckeWeil.Money.scale 508855 q133
        let q585 := q217 + q584
        have q586 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q585 _ q583
        have q587 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q586
        have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q556 _ q587
        have q589 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q581 q588
        have q593 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1863388 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1)) _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ q489 q147 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1005422 4096 q147))
        have q594 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q518 _ q593
        let q595 := OAI.NumberTheory.HeckeWeil.Money.scale 8192 (log E)
        let q596 := q585 + (q595 + (OAI.NumberTheory.HeckeWeil.Money.scale 155648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        let q597 := q537 + q596
        have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q597 _ q594
        have q599 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q555 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q505 _ q517 q150 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q484 _ _ q150
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q150)))
        have q600 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q597 _ q599
        have q601 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q598 q600
        have q602 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1863388 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326
          (log 1) + (q489 + OAI.NumberTheory.HeckeWeil.Money.scale 1005422 q147)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q517 _ q505 q143 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 q486 _ q178 q143
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q143)))
        have q603 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q597 _ q602
        have q605 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 500663 (log J)
        have q606 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q494 _ q605
        have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeft 500663 (q494 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J)) q495 q536 (log J) q606
        have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q607
        let q609 := OAI.NumberTheory.HeckeWeil.Money.scale 8192 q143
        let q610 := q505 + (q178 + q609)
        let q611 := OAI.NumberTheory.HeckeWeil.Money.scale 1863388 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1) + q491 + q610
        have q612 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q611 _ q608
        have q613 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1863388 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1)) _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 500663 q490 _ q489 q147 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 504759 500663 q147))
        have q614 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q610 _ q613
        have q615 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q597 _ q614
        have q616 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q612 q615
        have q617 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 500663 500663 q131
        have q618 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J)) _ q617
        have q619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q536 _ q618
        have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q619
        have q621 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q611 _ q620
        have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1863388 1009518 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1)) _ q626
        have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q491 _ q627
        have q629 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q610 _ q628
        let q630 := OAI.NumberTheory.HeckeWeil.Money.scale 1001326 q131
        let q631 := q630 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log J) + q534
        let q632 := q631 + q596
        have q633 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ q629
        have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1009518 1009518 q466
        have q635 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ q634
        have q636 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2872906 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1)) _ q635
        have q637 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q610 _ q636
        have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ q637
        have q639 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q633 q638
        have q641 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2511507 361399 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q642 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1)) _ q641
        let q643 := OAI.NumberTheory.HeckeWeil.Money.scale 2019036 q466 + q490
        have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q642
        have q645 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q610 _ q644
        have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ q645
        let q647 := OAI.NumberTheory.HeckeWeil.Money.scale 2511507 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326 (log 1) + q643 + q610
        let q648 := q647 + q632
        have q649 := OAI.NumberTheory.HeckeWeil.Money.payScale 19 19021 q648 (OAI.NumberTheory.HeckeWeil.Money.scale 2872906 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1001326
          (log 1) + q643 + q610 + q632) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q646
        have q650 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 155648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q559
        have q651 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q595 _ q650
        have q652 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q585 _ q651
        have q653 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q652
        have q654 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q647 _ q653
        let q655 := q585 + (q595 + (OAI.NumberTheory.HeckeWeil.Money.scale 155648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        let q656 := q631 + q655
        have q657 := OAI.NumberTheory.HeckeWeil.Money.payScale 19 4096 q648 (q647 + q656) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q654
        have q660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2511507 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q541
        have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q660
        have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q610 _ q661
        have q663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q656 _ q662
        let q664 := OAI.NumberTheory.HeckeWeil.Money.scale 2511507 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1) + q643
        let q665 := q664 + q610
        have q666 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q665 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 500663 q631 _ q655 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 500663 _ _ q534 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 500663 _ _ q630 _ q605)))
        have q668 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q566
        have q669 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q595 _ q668
        have q670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q585 _ q669
        let q671 := q630 + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log J) + q534
        have q672 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q671 _ q670
        have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q665 _ q672
        have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q664 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 77824 _ _ q505 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 77824 q178 _ q609 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 77824 _)))
        let q675 := q595 + (OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q676 := q671 + (q585 + q675)
        have q677 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q676 _ q674
        have q681 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2511507 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1)) _ q635
        let q682 := OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log B) + q609
        let q683 := q505 + q682
        have q684 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q683 _ q681
        have q685 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q676 _ q684
        have q686 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q682 _ q485
        let q687 := OAI.NumberTheory.HeckeWeil.Money.scale 2511507 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1) + q491
        have q688 := OAI.NumberTheory.HeckeWeil.Money.payRight 1009518 q683 (q507 + q682) q687 q467 q686
        have q689 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q676 _ q688
        have q691 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096 4096 q143
        have q692 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log B)) _ q691
        have q693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q507 _ q692
        have q694 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q687 _ q693
        have q695 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q676 _ q694
        let q696 := q507 + (OAI.NumberTheory.HeckeWeil.Money.scale 77824 (log B) + q486)
        let q697 := q687 + q696
        have q698 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q697 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ _ q671 q145 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q585 _ q675 q145
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q217 q498 q584 q145 q573)))
        have q701 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1009518 1501989 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q702 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1)) _ q701
        have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q491 _ q702
        have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q696 _ q703
        let q705 := q498 + q584 + q675
        let q706 := q535 + q705
        have q707 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q706 _ q704
        let q708 := OAI.NumberTheory.HeckeWeil.Money.scale 1009518 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1) + q491 + q696
        have q709 := OAI.NumberTheory.HeckeWeil.Money.payScale 500663 3 (q708 + q706) (q697 + q706) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q707
        have q710 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q705 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 500663 q495 _ q534 q131 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 500663 q494 q630 _ q131 q617))
        have q711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q697 _ q710
        have q712 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q709 q711
        have q713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q535 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 500663 _ _ q675 q133 (@OAI.NumberTheory.HeckeWeil.Money.payRight 500663 q584 _ q498 q133
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 508855 500663 q133)))
        have q714 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q708 _ q713
        have q716 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q535 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 504759 q500 _ q675 q133 (@OAI.NumberTheory.HeckeWeil.Money.payRight 504759 q499 _ q498 q133
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 504759 504759 q133)))
        have q717 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q708 _ q716
        have q718 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1009518 1009518 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q719 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 500663 (log 1)) _ q718
        have q720 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q491 _ q719
        have q721 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q696 _ q720
        let q722 := q500 + q675
        let q723 := q535 + q722
        have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q723 _ q721
        let q725 := q492 + q696
        have q726 := OAI.NumberTheory.HeckeWeil.Money.payScale 504759 2 (q708 + q723) (q725 + q723) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q724
        have q727 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q722 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 504759 q534 _ q495 q455 (@OAI.NumberTheory.HeckeWeil.Money.payRight 504759 q529 _ q496 q455
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 504759 q455)))
        have q728 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q727
        have q729 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q726 q728
        have q731 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q497 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q675 q500 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 q501 q595 _ _ q582))
        have q732 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q731
        have q733 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q492 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096 _ q487 q507 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096 _ _ q486 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 77824 4096 _)))
        have q734 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q503 _ q733
        have q743 := fun (q463 : q132 < q133) (q464 : q143 ≤ q145) (q465 : q466 < q467) (q468 : q469 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q466) (q470 : q131 = q148) (q471 : q143 = q151) (q472 : q145 = q153)
          (q473 : log E ≤ log B) (q474 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B) (q475 : log 1 ≤ log J) (q476 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q477 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
          (q478 : log 1 = 0) (q479 : q455 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q469) (q480 : q150 = OAI.NumberTheory.HeckeWeil.Money.scale 20 (log B)) (q481 : q147 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q467) =>
          have q512 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q508 q511 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q147 _ q481) :); have q522 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q519 q521
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q480) :); have q523 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q512 q522 :); have q540 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q527 q539
          (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q455 _ q479) :); have q546 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 500663 _) q545
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q478) :); have q547 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q540 q546 :); have q548 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q523 q547 :);
          have q572 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q565 q571 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q477) :); have q590 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q472 :);
          have q591 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q578 q589 q590 :); have q592 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q572 q591 :);
          have q604 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q601 q603 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q471) :); have q622 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q616 q621
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q470) :); have q623 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q604 q622 :); have q624 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q592 q623 :);
          have q625 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q548 q624 :); have q640 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1009518 _ _ q611 q469
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1009518 _ _ q596 q469 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1009518 q534 q536 _ q469 q530))) q639 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q469 _ q468) :);
          have q658 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q649 q657 q476 :); have q659 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q640 q658 :);
          have q667 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q663 q666 q475 :); have q678 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q673 q677 q474 :);
          have q679 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q667 q678 :); have q680 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q659 q679 :);
          have q690 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q685 q689 q465 :); have q699 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q695 q698 q464 :);
          have q700 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q690 q699 :); have q715 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q712 q714 q463 :);
          have q735 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q732 q734 q473 :); have q741 := (fun (q482 : q133 ≤ q456) => have q730 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q717 q729 q482 :);
          have q736 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q730 q735 :); have q737 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q715 q736 :); have q738 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q700 q737 :);
          have q739 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q680 q738 :); have q740 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q625 q739 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q740 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q741 :)
        have q746 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q2
        have q751 := fun (q744 : 0 < q17) => have q749 := (fun (q745 : q2 ≤ 0) => have q747 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q746 q745 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q747 q744 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q749 :)
        let q757 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + q80
        let q758 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q17 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q759 := q757 + q758
        let q760 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q17
        let q761 := q760 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q762 := q757 + q761
        have q763 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 1 q759 q762 q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ q17
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q17)))
        have q765 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 1
        have q766 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q80 _ q765
        have q767 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q761 _ q766
        let q768 := q89 + q761
        have q769 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 q768 q762 1 q767
        let q770 := q89 + (q760 + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        have q771 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 q768 q770 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 q761 _ q89 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ q760 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _)))
        let q774 := q760 + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q775 := q89 + q774
        have q776 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 q775 q770 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q89 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q760 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
        have q778 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q779 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q760 _ q778
        have q780 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q757 _ q779
        have q782 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q17
        have q783 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q782
        let q784 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2
        have q785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q784 _ q783
        have q786 := OAI.NumberTheory.HeckeWeil.Money.payZero 5000 (q784 + q758)
        have q793 := fun (q752 : OAI.NumberTheory.HeckeWeil.Money.scale 1 q17 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q2) (q753 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q754 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q755 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q2) => have q764 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ q2
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q80 _ _ q2 q84))) q763 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q752) :);
          have q772 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q769 q771 q753 :); have q773 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q764 q772 :); have q777 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q776
          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 q775 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 q89 q757 q774 _ q766)) q754 :); have q781 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q780
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q757 _ q761 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q80 _ _ q2 q84)) q755 :); have q791 := (fun (q756 : q17 ≤ 0) =>
          have q787 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q785 q786 q756 :); have q788 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q781 q787 :);
          have q789 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q777 q788 :); have q790 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q773 q789 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q790 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q791 :)
        have q794 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q2
        have q795 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q793 q794 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q121
        have q796 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q751 q795
        have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
        have q802 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q80 _ q801
        let q803 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q804 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q803 _ q802
        have q805 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
        have q806 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q803 _ q805
        have q807 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q804 q806
        let q809 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q810 := q89 + q809
        have q811 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q810 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q80 + q809) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q89 _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q80 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
        have q812 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q810 (q89 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q809 _ q89 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
        have q815 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q810 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q80 + q809) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q89 _ q809 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q80 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
        have q822 := fun (q797 : q3 = q3) (q798 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
          (q799 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
          have q808 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q807 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q803 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q797) :); have q813 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q811 q812 q798 :);
          have q814 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q808 q813 :); have q816 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q812 q815 q799 :); have q820 := (fun (q800 : q3 ≤ q2) =>
          have q817 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q803 q809 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3))) q806 q800 :); have q818 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q816 q817 :); have q819 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q814 q818 :);
          (OAI.NumberTheory.HeckeWeil.Money.crash _ q819 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q820 :)
        have q823 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q822 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
        have q824 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q796 q823
        have q825 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q795
        have q826 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hJ
        let q830 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q20
        let q831 := q19 + q830
        let q832 := q50 + q831
        have q833 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (q127 + (q16 + q831)) (q127 + q832) q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q127 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q16 q50 _ q12
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q13 q45 q15 q12 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q12))))
        have q834 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q830 _ q19 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q20))
        have q835 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q127 _ q834
        let q837 := log q12
        let q838 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q837
        have q844 := fun (q836 : q838 < q133) (q839 : 0 < q20) => have q842 := (fun (q840 : q20 ≤ q13) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q20 q133
          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q20) _ q13 q838 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q12 q837 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q12) 2) q839 q840) q836 :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q842 :)
        let q847 := log (B ^ 8 * q5)
        let q849 := log (B ^ 8)
        have q861 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 819200000 (log B)
        have q862 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ q861
        let q863 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q837
        let q864 := q250 + q863
        have q865 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q864 _ q862
        let q866 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q147
        let q867 := OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182669240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q866)
        have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q867 _ q865
        let q869 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q145
        let q870 := q869 + q236
        let q871 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q847
        let q872 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q849 + q871 + (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        let q873 := q870 + q872
        have q874 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q873 _ q868
        have q875 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 20 (q867 + (q187 + q178 + q864) + q873) (q867 + (q187 + OAI.NumberTheory.HeckeWeil.Money.scale 819200000 (log B) + q864) + q873) (log B) q874
        have q876 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q867 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q864 q150 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q187 _ q178 q150
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q150)))
        have q877 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q873 _ q876
        have q879 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q849
        have q880 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q871 _ q879
        have q881 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q880
        have q882 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q870 _ q881
        let q883 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q150
        let q884 := q867 + (q883 + q178 + q864)
        have q885 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q884 _ q882
        have q886 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 327680000 (log B)
        have q887 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q883 _ q886
        have q888 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q864 _ q887
        have q889 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q867 _ q888
        let q890 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q849 + q871
        let q891 := q870 + (q890 + (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q892 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q891 _ q889
        let q893 := q883 + OAI.NumberTheory.HeckeWeil.Money.scale 327680000 (log B) + q864
        let q894 := q867 + q893
        have q895 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 8 (q884 + q891) (q894 + q891) (log B) q892
        have q898 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20181768120000 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q899 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q898
        have q900 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q899
        have q901 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q893 _ q900
        let q902 := q870 + (q890 + (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q903 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q902 _ q901
        let q904 := OAI.NumberTheory.HeckeWeil.Money.scale 20181768120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q866
        let q905 := OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + q904
        let q906 := q905 + q893
        have q907 := OAI.NumberTheory.HeckeWeil.Money.payScale 450560000 2 (q906 + q902) (q894 + q902) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q903
        have q908 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
        have q909 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q908
        have q910 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q890 _ q909
        have q911 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q870 _ q910
        have q912 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q894 _ q911
        have q913 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q907 q912
        have q914 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 450560000 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
        have q915 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q914
        have q916 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q890 _ q915
        have q917 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q870 _ q916
        have q918 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q906 _ q917
        have q922 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q145
        have q923 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q922
        let q924 := q890 + (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
        have q925 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q924 _ q923
        have q926 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q906 _ q925
        have q927 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q924 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q236 _ q217 q133 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q222 _ _ q133
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q133)))
        have q928 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q906 _ q927
        have q929 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log E)
        let q930 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q133
        have q931 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q930 _ q929
        have q932 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q217 _ q931
        have q933 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q924 _ q932
        have q934 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q906 _ q933
        have q935 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q928 q934
        have q938 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q147
        have q939 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20181768120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q938
        have q940 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q939
        let q941 := q187 + OAI.NumberTheory.HeckeWeil.Money.scale 327680000 (log B)
        have q942 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q941 + q864) _ q940
        let q943 := q930 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)
        let q944 := q217 + q943
        let q945 := q944 + q924
        have q946 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q945 _ q942
        have q947 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q905 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q941 _ q864 q150 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q187 q883 _ q150
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q150)))
        have q948 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q945 _ q947
        have q949 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q946 q948
        let q950 := OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20181768120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q245)
        have q951 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q950 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q864 _ q941 q143 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q250 _ q863 q143
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q143)))
        have q952 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q945 _ q951
        have q955 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q847
        have q956 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q849) _ q955
        have q957 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q956
        have q958 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q944 _ q957
        let q959 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q143
        let q960 := q959 + q863
        let q961 := q941 + q960
        let q962 := q950 + q961
        have q963 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q962 _ q958
        let q964 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q847
        have q965 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q964 _ q879
        have q966 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q965
        have q967 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q944 _ q966
        have q968 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q962 _ q967
        have q969 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q968 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q962 _ _ q147 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q950 q905 q961 q147 q940))
        let q971 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q849 + q964
        let q972 := q944 + (q971 + (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q973 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q972 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13988551271492 _ q905 q961 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13988551271492 _ _ q904 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13988551271492 _)))
        let q974 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q904 + q961 + q972
        have q975 := OAI.NumberTheory.HeckeWeil.Money.payScale 2018258732 6931 q974 (q905 + q961 + q972) 1 q973
        have q976 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20181768120000 20182587320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q977 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q976
        have q978 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q977
        have q979 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q961 _ q978
        have q980 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q972 _ q979
        let q981 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 40364355440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q866) + q961 + q972
        have q982 := OAI.NumberTheory.HeckeWeil.Money.payScale 2018258732 10000 q974 q981 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q980
        have q987 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20184679630000 20179675810000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q988 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q987
        have q989 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q988
        have q990 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q961 _ q989
        have q991 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q972 _ q990
        let q992 := OAI.NumberTheory.HeckeWeil.Money.scale 20184679630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q866
        let q993 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q992 + q961 + q972
        have q994 := OAI.NumberTheory.HeckeWeil.Money.payScale 2017967581 10000 q993 q981 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q991
        have q995 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13988551271492 1
        have q996 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q992 _ q995
        have q997 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q961 _ q996
        have q998 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q972 _ q997
        let q999 := OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + q992 + q961 + q972
        have q1000 := OAI.NumberTheory.HeckeWeil.Money.payScale 2017967581 6932 q993 q999 1 q998
        have q1002 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20182587320000 2092310000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q1003 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q1002
        have q1004 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q1003
        have q1005 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q961 _ q1004
        have q1006 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q972 _ q1005
        let q1007 := OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 20182587320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q866)
        let q1008 := q1007 + q961
        let q1009 := q1008 + q972
        have q1010 := OAI.NumberTheory.HeckeWeil.Money.payScale 110000 19021 q1009 q999 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1006
        have q1011 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q908
        have q1012 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q971 _ q1011
        have q1013 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q944 _ q1012
        have q1014 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1013
        have q1015 := OAI.NumberTheory.HeckeWeil.Money.payScale 110000 4096 q1009 (q1008 + (q944 + (q971 + (OAI.NumberTheory.HeckeWeil.Money.scale 901120000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q1014
        have q1017 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q914
        have q1018 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q971 _ q1017
        have q1019 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q944 _ q1018
        have q1020 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1019
        have q1021 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 327680000 450560000 (log B)
        have q1022 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ q1021
        have q1023 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q960 _ q1022
        have q1024 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1007 _ q1023
        let q1025 := q944 + (q971 + (OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 450560000 (log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
        have q1026 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1025 _ q1024
        let q1030 := q187 + OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log B)
        have q1031 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1030 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q863 q959 q837 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q837))
        have q1032 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1007 _ q1031
        have q1033 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1025 _ q1032
        let q1034 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q837
        have q1035 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1007 + (q1030 + (q959 + q1034))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q872 q944 q847
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q971 _ _ q847 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q964 q871 _ q847 q955)))
        have q1037 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1007 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q1030 q143 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q250 q959 q1034 q143
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q143)))
        have q1038 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q944 + q872) _ q1037
        have q1041 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q133
        have q1042 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)) _ q1041
        let q1043 := q222 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)
        have q1044 := OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1043 q943 q869 q133 q1042
        have q1045 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q872 _ q1044
        let q1046 := q1030 + (q250 + q1034)
        let q1047 := q1007 + q1046
        have q1048 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1047 _ q1045
        have q1049 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20182587320000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q1050 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q1049
        have q1051 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13988551271492 1) _ q1050
        have q1052 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1046 _ q1051
        let q1053 := q869 + q1043 + q872
        have q1054 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1053 _ q1052
        have q1055 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q1047 + q1053) (q867 + q1046 + q1053) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1054
        have q1056 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q867 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q864 q1030 q837 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q1034 q863 q250 q837
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q837)))
        have q1057 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1053 _ q1056
        have q1058 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1055 q1057
        have q1060 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q867 + (q1030 + q864)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q870 _ q872 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q236 q1043 q869 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q222 _ q929)))
        have q1061 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q867 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q1030 _ q864 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q187 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 778240000 40960000 _)))
        have q1062 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q873 _ q1061
        have q1070 := fun (q845 : q143 ≤ q145) (q846 : q837 ≤ q847) (q848 : q847 = q849 + q147) (q850 : q143 = q151) (q851 : q145 = q153) (q852 : log E ≤ log B) (q853 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B)
          (q854 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q855 : log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
          (q856 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
          (q857 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q858 : q849 = OAI.NumberTheory.HeckeWeil.Money.scale 8 (log B))
          (q859 : q150 = OAI.NumberTheory.HeckeWeil.Money.scale 20 (log B)) => have q878 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q875 q877 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q859) :);
          have q896 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q858 :); have q897 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q885 q895 q896 :); have q919 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q913 q918
          (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q855) :); have q920 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q897 q919 :); have q921 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q878 q920 :);
          have q936 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q851 :); have q937 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q926 q935 q936 :); have q953 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q949 q952
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q850) :); have q954 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q937 q953 :); have q970 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q963 q969
          (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q847 _ q848) :); have q983 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q975 q982 q857 :); have q984 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q970 q983 :);
          have q985 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q954 q984 :); have q986 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q921 q985 :);
          have q1001 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q994 q1000 q856 :); have q1016 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1010 q1015 q854 :);
          have q1027 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1020 q1026 q853 :); have q1028 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1016 q1027 :);
          have q1029 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1001 q1028 :); have q1036 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1033 q1035 q846 :);
          have q1039 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1038 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q145 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q944 _ q872 q145
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q217 q869 q943 q145 q922))) q845 :); have q1040 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1036 q1039 :);
          have q1063 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1060 q1062 q852 :); have q1068 := (fun (q860 : q133 ≤ q838) => have q1059 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1048 q1058 q860 :);
          have q1064 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1059 q1063 :); have q1065 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1040 q1064 :); have q1066 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1029 q1065 :);
          have q1067 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q986 q1066 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1067 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1068 :)
        have q1079 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q26 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q24 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24 4 q6)))
        have q1080 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q22 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q10 q26 _ q4
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q4))) q1079
        let q1083 := OAI.NumberTheory.HeckeWeil.Money.scale 28 q6
        have q1084 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1083 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q7)
        have q1085 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q1084
        let q1086 := q13 + q34 + q21
        have q1087 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1086 _ q1085
        let q1088 := q26 + (q1083 + q37)
        have q1089 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1088 _ q36
        have q1090 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1087 q1089
        have q1094 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q10 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q1083 _ q37 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 28 4 q6)))
        have q1098 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 16 _ _ q10 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 16 _ _ q37 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 32 16 q6)))
        have q1100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 24 _ _ q10 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24 _ _ q37 q6
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24 24 q6)))
        let q1101 := q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 24 q6 + q37)
        have q1102 := OAI.NumberTheory.HeckeWeil.Money.payScale 3 8 (q1101 + q62) (q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 48 q6 + q37) + q62) q6 q1100
        have q1103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1101 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3 _ _ q50 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3 q51 q830 q61 q20
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3 q20)))
        have q1106 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 4 (q1101 + q832) (q1101 + (q50 + (q61 + q830))) q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q832 _ q1101 q18
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q831 _ q50 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q19 q61 q830 q18 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q18))))
        have q1107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q830 _ q19 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q20))
        have q1108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1101 _ q1107
        have q1116 := fun (q1071 : q7 = q7) (q1072 : q14 = q14) (q1073 : q20 = q20) (q1074 : q4 ≤ q6) (q1075 : 0 < q6) (q1076 : q136 < q20) (q1077 : q19 < q20) => have q1081 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1071 :);
          have q1082 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q22 q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q10 q7
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q24 q37 _ q7 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q7)))) q1080 q1081 :); have q1091 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1072 :);
          have q1092 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ q22 _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q16 q21 q14
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q34 q15 q13 q14 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q14)))) q1090 q1091 :); have q1093 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1082 q1092 :);
          have q1095 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ q1088 q62 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q10 q26 _ q4
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q4))) q1094 q1074 :); have q1096 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 4 _ _ _ q20 q20
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q1088 q20 q47) (@OAI.NumberTheory.HeckeWeil.Money.payPlus 4 _ _ _ q14 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q1088 q14 q52)
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ q62 q1088 q18 q55)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q20 q20 q1073)) q1095 :); have q1097 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1093 q1096 :);
          have q1099 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 16 _) q1098 q1075 :); have q1104 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1102 q1103 q1076 :);
          have q1105 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1099 q1104 :); have q1109 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1106 q1108 q1077 :); have q1114 := (fun (q1078 : q12 ≤ 0) =>
          have q1110 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q22 _ q1101 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q16 q50 q21 q12
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q13 q45 q15 q12 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q12)))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 4 _) q1078 :);
          have q1111 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1109 q1110 :); have q1112 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1105 q1111 :); have q1113 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1097 q1112 :);
          (OAI.NumberTheory.HeckeWeil.Money.crash _ q1113 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1114 :)
        have q1118 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast m) 2
        have q1119 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1118 q402
        have q1120 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1119 q404
        have q1121 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1120 q406
        have q1122 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 8
        have q1123 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
        have q1124 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q1123
        have q1125 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 7
        have q1126 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1124 q1125
        have q1127 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1122 q1126
        have q1128 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1127 q65
        have q1129 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1121 q1128
        have q1130 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1129 ht
        have q1132 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 8 q365
        have q1133 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1132 q123
        have q1134 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1133
        have q1141 := fun (q1 : ¬adelicCost ↥L ≤ B ^ 20 * q3 ^ 2) => have q397 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q396 q1 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q397 :);
          have q422 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q385 q398 q421 :); have q423 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q359 _ _ _ q360 q367 q422 :);
          have q427 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q426 q398 :); have q428 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q427 q421 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q428 :);
          have q436 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q358 q423 q424 q425 q429 q431 q432 q433 q434 q435 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
          (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 20) :); have q447 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q444 q428 q446 :); have q448 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q140 q436 q447 :);
          have q449 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q128 q129 q448 :); have q450 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q125 q449 :);
          have q827 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q743 q436 q423 q824 q825 q424 q425 q429 q431 q433 q826 q434 q435 log_one (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q17 2)
          (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 20) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 2) :); have q828 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q462 q827 q447 :);
          have q829 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q452 q453 q828 :); have q1117 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1116
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q41 q58 q68 q124 q448 q828 :); have q1131 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1117 q1130 :);
          have q1135 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1070 q423 q1131 q1134 q425 q429 q431 q433 q434 q435 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
          (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 20) :); have q1136 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q844 q1135 q447 :);
          have q1137 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q833 q835 q1136 :); have q1138 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q829 q1137 :);
          have q1139 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q450 q1138 :); have q1140 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q71 q1139 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1140 :)
        exact q0 (Classical.byContradiction q1141)); intro hc)
    refine ⟨u,L,inferInstance,T.base_le_field ..,smooth.defined_field _,report.rat hu,
      by (set_option backward.isDefEq.respectTransparency false in
          let q2 := 1 + log (Nat.cast m)
          have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 204800000 (log B)
          let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 (log (B ^ 20))
          have q5 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q4 _ q3
          let q6 := q2 ^ 2
          let q7 := log q6
          let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q7
          have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q5
          have q10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q9
          let q11 := log (q6 * B ^ 20)
          let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q11
          let q13 := log (AV.height X u * Nat.cast m ^ 2)
          let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q13
          let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 (log (B ^ 8))
          let q16 := q14 + q15
          let q17 := q12 + q16
          let q18 := B ^ 8 * q6
          let q19 := log q18
          let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q19
          let q21 := q20 + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
          let q22 := q17 + q21
          have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q10
          let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q8 + (q4 + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log B)))
          have q25 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 20 (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q8 + (q4 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B))) + q22) (q24 + q22) (log B) q23
          have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 (log (B ^ 20))
          have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q26
          have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q27
          have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q28
          have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q29
          have q31 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 20)
          have q32 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q25 q30 q31
          have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q16 q12 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q15 q14 _
            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 _)))
          let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (log (B ^ 20))
          let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q8 + (q34 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)))
          have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q33
          have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 (log B)
          have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q37
          have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q38
          have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q39
          let q41 := q12 + (q14 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (B ^ 8)))
          let q42 := q41 + q21
          have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _ q40
          let q44 := q34 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log B)
          let q45 := q8 + q44
          let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q45
          have q47 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 8 (q35 + q42) (q46 + q42) (log B) q43
          have q48 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 8)
          have q49 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q47 q48
          have q50 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q32 q49
          have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5658969720000 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
          have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1) _ q51
          have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q52
          let q54 := q41 + (q20 + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
          have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q54 _ q53
          let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5658969720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q45
          have q57 := OAI.NumberTheory.HeckeWeil.Money.payScale 122880000 2 (q56 + q54) (q46 + q54) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q55
          have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
          have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q58
          have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q59
          have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q60
          have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q61
          have q63 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q57 q62
          have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122880000 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
          have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q64
          have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q65
          have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q66
          have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q67
          have q69 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q63 q68 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
          have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 q19
          have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q70
          have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q71
          have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q72
          let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19
          let q75 := q74 + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
          have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q16 q12 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q15 q14 _
            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 _)))
          have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q76
          have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q7
          let q79 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q7
          have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q8 q79 q44 q7 q78
          have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5658969720000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q80
          let q82 := q17 + q75
          have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q81
          have q84 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q77 q83
          have q85 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q2 1) (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN B 10)
          have q86 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast m) 2
          have q87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
          have q88 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
          have q89 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q87 q88
          have q90 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (Nat.cast m) 1
          have q91 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q89 q90
          have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q86 q91
          have q93 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (AV.height X u)
          have q94 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q92 q93
          have q95 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast m ^ 2) (AV.height X u)
          have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q94 q95
          have q97 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 20
          have q98 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19
          have q99 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q98
          have q100 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 19
          have q101 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q99 q100
          have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q97 q101
          have q103 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 2
          have q104 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q103 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _
            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q88) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 1))
          have q105 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q102 q104
          have q106 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (B ^ 20) q6
          have q107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q105 q106
          have q108 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q96 q107
          have q112 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 8
          have q113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
          have q114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q113
          have q115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 7
          have q116 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q114 q115
          have q117 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q112 q116
          have q118 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q117 q104
          have q119 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q96 q118
          have q120 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q119 ht
          have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log B)) _ q26
          have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q125
          have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5658969720000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q126
          have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q127
          have q129 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ _ q82 q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ _ q7
            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q8 q79 _ q7 q78))) q128
          let q130 := q8 + (q4 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log B))
          let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5658969720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q130
          have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q17 _ q75 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q12 _ q16 q11
            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q11)))
          have q140 := fun (q133 : 0 < q18) (q134 : 0 ≤ B ^ 8) => have q138 := (fun (q135 : q6 ≤ 0) => have q136 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q134 q135 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q136 q133 :) :);
            (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q138 :)
          have q142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
          have q143 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
          have q144 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q143 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
          have q145 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q144 hB
          have q146 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q142 q145
          have q147 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 20 q146
          have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3922402249188 1
          have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5658969720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q154
          have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q155
          let q157 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q11
          let q158 := q157 + q16
          let q159 := q158 + q75
          have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q156
          let q161 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5658969720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q130 + q159
          have q162 := OAI.NumberTheory.HeckeWeil.Money.payScale 565921548 6931 q161 (q131 + q159) 1 q160
          have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5658969720000 5659215480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
          have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q163
          have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q164
          have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q165
          let q167 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 11318185200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q130 + q159
          have q168 := OAI.NumberTheory.HeckeWeil.Money.payScale 565921548 10000 q161 q167 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q166
          have q169 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q162 q168 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
          have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5659786110000 5658399090000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
          have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q170
          have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q171
          have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q172
          let q174 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659786110000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q130 + q159
          have q175 := OAI.NumberTheory.HeckeWeil.Money.payScale 565839909 10000 q174 q167 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q173
          let q176 := OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659786110000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q130 + q159
          have q177 := OAI.NumberTheory.HeckeWeil.Money.payScale 565839909 6932 q174 q176 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3922402249188 _ _ q159 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3922402249188 _ _ q130 _
            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3922402249188 _ _ _ _ q154)))
          have q178 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q175 q177 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
          have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5659215480000 570630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
          have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1) _ q179
          have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q180
          have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q181
          let q183 := OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q130
          let q184 := q183 + q159
          have q185 := OAI.NumberTheory.HeckeWeil.Money.payScale 30000 19021 q184 q176 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q182
          have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q183 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 q75 _ q158 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ q74 _
            (@OAI.NumberTheory.HeckeWeil.Money.payRight 122880000 _ _ _ _ q58)))
          have q187 := OAI.NumberTheory.HeckeWeil.Money.payScale 30000 4096 q184 (q183 + (q158 + (q74 + (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q186
          have q188 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
          have q189 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q185 q187 q188
          have q190 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q178 q189
          have q191 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q169 q190
          have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q64
          have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q192
          have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q193
          have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q183 _ q194
          have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 122880000 (log B)
          have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q4 _ q196
          have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q197
          have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3922402249188 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5659215480000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q198
          let q200 := q74 + (OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122880000 (log
            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
          have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q158 + q200) _ q199
          have q202 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q142 q145
          have q203 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q195 q201 q202
          have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 q13
          let q205 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q13
          have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q205 q14 q15 q13 q204
          have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q206
          have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q200 _ q207
          have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q208
          have q212 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q11
          have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q205 + q15) _ q212
          have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q213
          have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q214
          have q221 := fun (q1 : ¬Nat.cast m ^ 2 * AV.height X u ≤ B ^ 20 * q2 ^ 2) => have q109 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q108 q1 :); have q110 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q109 :);
            have q111 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q85 q110 :); have q121 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q111 q120 :); have q122 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q121 :);
            have q123 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q122 :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q73 q84 q123 :); have q141 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q140 q121
            (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN B 4) :); have q148 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q141 q147 :); have q149 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q148 :);
            have q150 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q129 q132 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q149) :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q124 q150 :);
            have q152 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q69 q151 :); have q153 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q50 q152 :); have q210 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q111 q120 :);
            have q211 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q209 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ q24 q19 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 q200 q21 _ q19
            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q74 q20 _ q19 q70))) q210 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q215 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q22 q24 q13
            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ q17 q21 q13 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q16 q12 q13 q206))) (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q148 q110) :);
            have q217 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q211 q216 :); have q218 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q203 q217 :); have q219 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q191 q218 :);
            have q220 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q153 q219 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q220 :)
          exact Classical.byContradiction q221),?_,hc,?_,?_⟩
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @IsScalarTower.rat ℚ ℂ Rat.instDivisionRing.toRing Complex.addCommGroup ((NormedAlgebra.toNormedSpace ℂ).toModule) Semiring.toModule ((NormedAlgebra.toNormedSpace ℂ).toModule)
       let q3 := log (Nat.cast m)
       let q4 := 1 + q3
       have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 819200000 (log B)
       let q6 := B ^ 20
       let q7 := log (q4 * q6)
       let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q7
       have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q8 _ q5
       let q10 := log q4
       let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q10
       let q12 := log (Nat.cast (finrank ℚ ↥(Action.field T.toAction V u)))
       let q13 := log q12
       let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q13
       let q15 := q11 + q14
       have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q9
       let q17 := log q6
       let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q17
       let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 39614508360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18)
       have q20 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q16
       let q21 := 1 + q12
       let q22 := q21 ^ 2
       let q23 := log q22
       let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q23
       let q25 := log q21
       let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q25
       let q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q22
       let q28 := log q27
       let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q28
       let q30 := q26 + q29
       let q31 := q24 + q30
       let q32 := q4 ^ 2
       let q33 := log q32
       let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q33
       let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 860160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q34
       let q36 := q32 * q6
       let q37 := log q36
       let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q37
       let q39 := q38 + OAI.NumberTheory.HeckeWeil.Money.scale 860160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       let q40 := q35 + q39
       let q41 := q31 + q40
       have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q20
       let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + q8
       let q44 := q43 + q15
       let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000 (log B) + q8
       let q46 := q19 + (q45 + q15)
       have q47 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 20 (q19 + q44 + q41) (q46 + q41) (log B) q42
       have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 40960000 q17
       have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 39614508360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q48
       have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1) _ q49
       have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q50
       have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q51
       have q53 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 20)
       have q54 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q47 q52 q53
       have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 _ q30 q24 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ q26 q29 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q25)))
       let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 122880000 q17
       let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 39614508360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q56)
       let q58 := q57 + q44
       have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q55
       let q60 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q25
       let q61 := q60 + q29
       let q62 := q24 + q61
       have q63 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q58 + (q62 + q40)) (q58 + q41) q25 q59
       have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q62 _ q40 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q24 _ q61 q23
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q23)))
       have q65 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q63 q64 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q23 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q21 2))
       let q66 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q23 + q61
       have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q35 q39 q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q34 _ q33
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q33)))
       have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q67
       have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q15 _ q43 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 q11 _ q14 q10
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 q10)))
       let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q33
       let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 860160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q70
       let q72 := q66 + (q71 + q39)
       have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q72 _ q69
       let q74 := q43 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q10 + q14)
       let q75 := q57 + q74
       have q76 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q58 + q72) (q75 + q72) q10 q73
       have q77 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q68 q76 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q33 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 2))
       have q78 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q65 q77
       have q79 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q54 q78
       have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 39612788040000 1720320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q80
       have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1) _ q81
       have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q82
       let q84 := q38 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       let q85 := q66 + (q71 + q84)
       have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q85 _ q83
       let q87 := OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 39612788040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q56) + q74
       have q88 := OAI.NumberTheory.HeckeWeil.Money.payScale 860160000 2 (q87 + q85) (q75 + q85) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q86
       have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 860160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q89
       have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q90
       have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q91
       have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q92
       have q94 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q88 q93
       have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 860160000 q71 _ q84 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 860160000 _ _ q70 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 860160000 860160000 _)))
       have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q95
       have q97 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q94 q96 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
       let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 39612788040000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q17)
       have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q15 _ q43 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 q11 _ q14 q10
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 q10)))
       let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 1720320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q70
       let q101 := q66 + (q100 + q84)
       have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q99
       have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 81920000 q17
       have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 39612788040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q103
       have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1) _ q104
       have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q105
       have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q106
       have q108 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q102 q107
       have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 q43 _ q15 q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q8 _ _ q7
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 q7)))
       have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q109
       have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 117355692 10000 1
       let q117 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3
       have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q116
       let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q118
       have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q3
       have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1) _ q121
       have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q122
       have q124 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q120 q123
       let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q117
       let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q4
       let q128 := q127 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q129 := q126 + q128
       have q130 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 6931 q129 (OAI.NumberTheory.HeckeWeil.Money.scale 117355692 1 + q117 + q128) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ q117 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117355692 _)))
       let q131 := q126 + (q127 + OAI.NumberTheory.HeckeWeil.Money.scale 338640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q132 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 10000 q129 q131 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 q128 _ q126 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 169320000 _ _ q127 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 169320000 _)))
       let q135 := q127 + OAI.NumberTheory.HeckeWeil.Money.scale 169330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q136 := q126 + q135
       have q137 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 10000 q136 q131 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q126 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 169310000 _ _ q127 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169330000 169310000 _)))
       have q138 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 6932 q136 (OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + q117 + q135) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 q126 _ q135 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117365692 _ _ q117 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117365692 _)))
       have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q4
       have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q141
       let q143 := OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3
       have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ q142
       have q145 := OAI.NumberTheory.HeckeWeil.Money.payZero 10000 (q143 + q119)
       have q152 := fun (q111 : q4 = q4) (q112 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q113 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q114 : log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q3) => have q125 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q119 _ _ q4
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q4))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q111) :);
         have q133 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q130 q132 q112 :); have q134 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q125 q133 :);
         have q139 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q137 q138 q113 :); have q140 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q128 q135 _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q127 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 10000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q128 q3 q122) q114 :); have q150 := (fun
         (q115 : q4 ≤ 0) => have q146 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q145 q115 :); have q147 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q140 q146 :);
         have q148 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q139 q147 :); have q149 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q134 q148 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q149 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q150 :)
       have q153 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
       have q154 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
       have q155 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
       have q156 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q154 q155
       have q157 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q156 hm
       have q158 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q153 q157
       have q159 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q152 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q158
       have q160 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
       have q161 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
       have q162 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q161 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
       have q163 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q162 hB
       have q164 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q160 q163
       have q165 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 20 q164
       have q166 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q159 q165
       have q167 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q166
       have q168 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q108 q110 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q167)
       have q169 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q97 q168
       have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q37
       have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q170
       have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q171
       have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q172
       let q174 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q7 + q15
       let q175 := q98 + q174
       have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q173
       have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q33
       have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q70 q34 (OAI.NumberTheory.HeckeWeil.Money.scale 1720320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) q33 q177
       let q179 := OAI.NumberTheory.HeckeWeil.Money.scale 1720320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q34
       let q180 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q37
       let q181 := q180 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q100 q179 q181 q33 q178
       have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q182
       have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q183
       have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q17
       have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 39612788040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q185
       have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1) _ q186
       have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q187
       let q189 := q179 + q181
       let q190 := q66 + q189
       have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q190 _ q188
       have q192 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q184 q191
       have q193 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q159
       have q194 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q193 q165
       have q195 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q194
       have q196 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q195
       have q197 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q176 q192 q196
       have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1679360000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
       have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ q198
       have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q181 _ q199
       have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q62 _ q200
       let q202 := OAI.NumberTheory.HeckeWeil.Money.scale 39612788040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18
       let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1 + q202 + q174
       have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q201
       have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q189 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q24 _ q61 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q23))
       have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 (q62 + q189) q190 q203 q23 q205
       have q207 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q204 q206
       let q208 := OAI.NumberTheory.HeckeWeil.Money.scale 1679360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q34
       let q209 := q208 + q181
       have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q209 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q61 _ q24 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q29 _ q60 q28
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q28)))
       have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q210
       have q212 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q22
       have q213 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
       have q214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12
       have q215 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 20
       have q216 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19
       have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q216
       have q218 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 19
       have q219 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q217 q218
       have q220 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q215 q219
       have q221 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q220 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)
       have q222 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q6 q4
       have q223 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q221 q222
       have q224 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q214 q223
       have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 27456815744316 1
       have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q202 _ q236
       have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q237
       let q239 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q28
       let q240 := q60 + q239
       let q241 := q24 + q240
       let q242 := q241 + q209
       have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q238
       let q244 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q202 + q174 + q242
       have q245 := OAI.NumberTheory.HeckeWeil.Money.payScale 3961450836 6931 q244 (q203 + q242) 1 q243
       have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 39612788040000 39614508360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q246
       have q248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q247
       have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q248
       have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q249
       let q251 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 79227296400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18) + q174 + q242
       have q252 := OAI.NumberTheory.HeckeWeil.Money.payScale 3961450836 10000 q244 q251 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q250
       have q253 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q245 q252 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
       have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 39618502770000 39608793630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q254
       have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q255
       have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q256
       have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q257
       let q259 := OAI.NumberTheory.HeckeWeil.Money.scale 39618502770000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18
       let q260 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q259 + q174 + q242
       have q261 := OAI.NumberTheory.HeckeWeil.Money.payScale 3960879363 10000 q260 q251 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q258
       let q262 := OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1 + q259 + q174 + q242
       have q263 := OAI.NumberTheory.HeckeWeil.Money.payScale 3960879363 6932 q260 q262 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27456815744316 _ _ q242 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27456815744316 _ _ q174 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27456815744316 _ _ q259 _ q236)))
       have q264 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q261 q263 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 39614508360000 3994410000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q265
       have q267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27456815744316 1) _ q266
       have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q267
       have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q268
       let q270 := q19 + q174
       let q271 := q270 + q242
       have q272 := OAI.NumberTheory.HeckeWeil.Money.payScale 210000 19021 q271 q262 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q269
       have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 860160000 q209 _ q241 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 860160000 q181 _ q208 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 860160000 _ _ q180 _ q89)))
       let q274 := q180 + OAI.NumberTheory.HeckeWeil.Money.scale 860160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       have q275 := OAI.NumberTheory.HeckeWeil.Money.payScale 210000 4096 q271 (q270 + (q241 + (q208 + q274))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q273
       have q276 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
       have q277 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q272 q275 q276
       have q278 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q264 q277
       have q279 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q253 q278
       have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 860160000 819200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
       have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ q280
       have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q281
       have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q241 _ q282
       have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q270 _ q283
       let q285 := q35 + q274
       let q286 := q241 + q285
       have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q286 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 819200000 q174 _ q19 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000 _ _ q15 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000 _ _ _ _ q5)))
       have q288 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q160 q163
       have q289 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q284 q287 q288
       have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 q7
       have q291 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 819200000 (log B)) _ q290
       have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q291
       have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q292
       have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q286 _ q293
       have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 q13
       have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q14 (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q13) q11 q13 q295
       have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q296
       have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q297
       have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q286 _ q298
       have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q25
       have q303 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q302
       let q304 := q26 + q239
       have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q240 q304 q24 q25 q303
       have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q285 _ q305
       have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q306
       have q308 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q12
       have q309 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q21
       have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
       let q315 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q12
       have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q315 _ q314
       let q317 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q21 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q318 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q316
       have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q12)
       have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q319
       have q321 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q318 q320
       let q323 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q315
       let q324 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q21
       let q325 := q324 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q326 := q323 + q325
       have q327 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q326 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q315 + q325) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q315 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
       have q328 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q326 (q323 + (q324 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q325 _ q323 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q324 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
       have q331 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q326 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q315 + q325) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q323 _ q325 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q315 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
       have q338 := fun (q310 : q21 = q21) (q311 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q312 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
         have q322 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q321 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q317 _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q21
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q21))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q310) :); have q329 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q327 q328 q311 :);
         have q330 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q322 q329 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q328 q331 q312 :); have q336 := (fun (q313 : q21 ≤ q12) =>
         have q333 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q317 q325 _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q324 _ q21
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q21))) q320 q313 :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q332 q333 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q330 q334 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q335 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q336 :)
       have q339 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q21
       have q340 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q338 q339 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q28
       have q344 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q343
       have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q30 q304 q24 q28 q344
       have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q31 (q24 + q304) q285 q28 q345
       have q347 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q346
       have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 860160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q170
       have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q348
       have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q349
       have q351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q350
       have q352 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q27
       have q353 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q36
       let q355 := rdLog ↥(Action.field T.toAction V u)
       let q356 := q27 + q355
       let q360 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q355
       have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q27)
       let q362 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q356
       let q363 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q36
       let q364 := q362 + q363
       have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q361
       have q366 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q355
       have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q27) _ q366
       have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q367
       have q369 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q365 q368
       have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q356
       have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q371
       let q373 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q27 + q360
       have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q373 _ q372
       have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q362 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q36)
       have q376 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q373 _ q375
       have q383 := fun (q354 : q356 = q356) (q357 : q356 ≤ q36) (q358 : 0 ≤ q355) => have q370 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q369 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q364 _ _ q356
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q362 _ q363 q356 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q356))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q354) :);
         have q377 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q374 q376 q357 :); have q378 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q370 q377 :); have q381 := (fun (q359 : q36 < q27) =>
         have q379 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q355 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q373 _ _ q355
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q360 _ _ q355 q366)) q358) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q36 q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q364 _ _ q36 q375)
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q364 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q27 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q27))) q359) :);
         have q380 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q378 q379 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q380 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q381 :)
       have q384 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q356
       have q385 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q161 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q21 q21 _ _ q339 q154) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q21 1)))
       have q386 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q355
       have q387 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q385 q386
       have q388 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q220 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q4 _)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q154)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 1)))
       have q389 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q6 q32
       have q390 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q388 q389
       have q391 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q387 q390
       have q392 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q391 hc
       have q393 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q383 q384 q392 (@rdLog_nonneg _ _ this)
       have q400 := fun (q1 : ¬log (Nat.cast (finrank ℚ ↥L)) ≤ B ^ 20 * q4) => have q225 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q224 q1 :); have q226 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q225 :);
         have q227 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q166 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q226) :); have q228 := (OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q213 q227 :);
         have q229 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q228 :); have q230 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q212 q229 :); have q231 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q230 :);
         have q232 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q207 q211 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q231) :); have q233 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q197 q232 :);
         have q234 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q169 q233 :); have q235 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q79 q234 :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q294 q299
         (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ q12 q166 q226) :); have q301 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q289 q300 :);
         have q341 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q308 _ _ _ q309 q227 q340 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q299 q307 q341 :);
         have q394 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q352 _ _ _ q353 q230 q393 :); have q395 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q347 q351 q394 :);
         have q396 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q342 q395 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q301 q396 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q279 q397 :);
         have q399 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q235 q398 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q399 :)
       exact Classical.byContradiction q400)
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Finset.mem_insert_self Nat.Primes Nat.instDecidableEqPrimes p S
       let q4 := log (Nat.cast p.val)
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q4
       let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q6
       have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
       let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 402056 1 + OAI.NumberTheory.HeckeWeil.Money.scale 60 J
       have q10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q8
       let q11 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0 * J
       let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 20 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 580000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (B ^ 20))
       let q14 := log (rexp q11)
       let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 20 q14
       let q16 := q12 + (q13 + (OAI.NumberTheory.HeckeWeil.Money.scale 20 (log B) + q15))
       have q17 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q10
       let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
       let q19 := q18 + q7
       let q20 := q9 + q19
       let q21 := q20 + q16
       have q22 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q21 (q9 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4 + q7) + q16) q4 q17
       have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q19 _ q9 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q7 _ q18 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6)))
       let q24 := q18 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q6
       let q25 := q9 + q24
       let q26 := q25 + q16
       have q27 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q21 q26 q6 q23
       have q28 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 0 1 q4
       have q29 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q22 q27 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q28)
       have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20 (log B)
       have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q30
       let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + q15
       have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight 20 q32 (OAI.NumberTheory.HeckeWeil.Money.scale 20 (log B) + q15) q13 (log B) q31
       have q34 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q33
       have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ q34
       have q36 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 20 (q25 + (q12 + (q13 + q32))) q26 (log B) q35
       have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (B ^ 20))
       have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q37
       have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q38
       have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ q39
       have q41 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 20)
       have q42 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q40 q41
       have q43 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q29 q42
       have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 402056 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 60 J)
       have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q44
       let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (B ^ 20))
       let q47 := q46 + q32
       let q48 := q12 + q47
       have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q48 _ q45
       let q50 := OAI.NumberTheory.HeckeWeil.Money.scale 402056 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 J + q24
       let q51 := q50 + q48
       have q52 := OAI.NumberTheory.HeckeWeil.Money.payScale 20 3 q51 (q25 + q48) J q49
       have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20 q12 _ q47 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20 _ _ _ q11
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20 20 q11)))
       have q54 := OAI.NumberTheory.HeckeWeil.Money.payScale 20 1 q51 (q50 + (OAI.NumberTheory.HeckeWeil.Money.scale 40 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 580000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q47)) q11 q53
       have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 2 0 J
       have q56 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q54 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q55)
       have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20 20 q14
       have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q57
       have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q58
       have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q59
       have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ q60
       have q62 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_exp q11)
       have q63 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q61 q62
       have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6)
       have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 402056 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 J) _ q64
       let q66 := q46 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + OAI.NumberTheory.HeckeWeil.Money.scale 40 q14)
       let q67 := q12 + q66
       have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q65
       have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 402056 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 J)
       have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q69
       have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q70
       have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q4 2
       have q73 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
       have q74 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q73
       have q75 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
       have q76 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q74 q75
       have q77 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q76
       have q78 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
       have q79 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q77 q78
       have q80 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q72 q79
       have q81 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr J) q80
       have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 401998 58 1
       have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 J) _ q88
       have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q89
       have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q90
       have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 401998 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 58 J)
       have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q92
       have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q93
       have q95 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q91 q94 hJ
       have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 401998 1
       have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 60 J) _ q96
       have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q97
       have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q98
       let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 60 J + q19
       let q101 := q100 + q67
       have q102 := OAI.NumberTheory.HeckeWeil.Money.payScale 58 6931 q101 (OAI.NumberTheory.HeckeWeil.Money.scale 401998 1 + OAI.NumberTheory.HeckeWeil.Money.scale 60 J + q19 + q67) 1 q99
       have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 580000 q12 _ q66 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 580000 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 580000 580000 _)))
       have q104 := OAI.NumberTheory.HeckeWeil.Money.payScale 58 10000 q101 (q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 20 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 1160000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q66)) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q103
       have q105 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q102 q104 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
       have q106 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q95 q105
       have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 402056 1
       have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 60 J) _ q107
       have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q108
       have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q109
       have q111 := OAI.NumberTheory.HeckeWeil.Money.payScale 58 6932 q101 (q20 + q67) 1 q110
       have q112 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q104 q111 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q60
       have q114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 2
       have q115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q114 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr J)
       have q116 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q115
       have q117 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q116 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
       have q118 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q117 hr
       have q119 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (exp_pos q11) q118
       have q120 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q113 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20 q48 _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20 q47 _ q12 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 20 q32 _ q46 _ q31))) q119
       have q121 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (exp_pos q11) q118
       have q122 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 20 q121
       have q123 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 20
       have q124 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19
       have q125 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q124
       have q126 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 19
       have q127 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q125 q126
       have q128 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q123 q127
       have q129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast p.val)
       have q130 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q128 q129
       have q131 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q130 hp
       have q132 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q122 q131
       have q133 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q16 _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q12 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q13 q46 _ _ q37))) q17 q132
       have q134 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q120 q133
       have q135 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q112 q134
       have q136 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q106 q135
       have q138 := fun (q3 : ¬J < q4 / 2) => have q82 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q81 q3 :); have q83 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q82 :);
         have q84 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q68 q71 q83 :); have q85 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q63 q84 :); have q86 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q56 q85 :);
         have q87 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q43 q86 :); have q137 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q87 q136 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q137 :)
       have q140 := fun (q1 : Pad p) => LE.le.trans_lt (diff _ q2 q1) (Classical.byContradiction q138)
       exact @unram_of_small pads _ (@inferInstance _ this) _ q140)
    · exact fun q hq e => (diff q (Finset.mem_insert_of_mem hq) e).trans
        (by (set_option backward.isDefEq.respectTransparency false in
             let qq2 := B ^ 20
             let qq3 := OAI.NumberTheory.HeckeWeil.Money.scale 24841880911524 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 35841698040000 (log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log qq2))
             let qq4 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
             let qq5 := qq4 + (OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
             have qq6 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 20 (qq3 + qq5) (qq3 + (OAI.NumberTheory.HeckeWeil.Money.scale 819200000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log B)
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 819200000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 819200000 _)))
             have qq7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log qq2)
             have qq8 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35841698040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq7
             have qq9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24841880911524 1) _ qq8
             have qq10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq5 _ qq9
             have qq11 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 20)
             have qq12 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq6 qq10 qq11
             have qq13 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35840141560000 1556480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             let qq14 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log qq2)
             have qq15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq14 _ qq13
             have qq16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24841880911524 1) _ qq15
             let qq17 := qq4 + (OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
             have qq18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq17 _ qq16
             let qq19 := OAI.NumberTheory.HeckeWeil.Money.scale 35840141560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq14
             let qq20 := OAI.NumberTheory.HeckeWeil.Money.scale 24841880911524 1 + qq19
             let qq21 := OAI.NumberTheory.HeckeWeil.Money.scale 24841880911524 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 35841698040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq14)
             have qq22 := OAI.NumberTheory.HeckeWeil.Money.payScale 778240000 2 (qq20 + qq17) (qq21 + qq17) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq18
             have qq23 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
             have qq24 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ qq23
             have qq25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq4 _ qq24
             have qq26 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq21 _ qq25
             have qq27 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq22 qq26
             have qq28 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 778240000 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
             have qq29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ qq28
             have qq30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq4 _ qq29
             have qq31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq20 _ qq30
             have qq32 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq27 qq31 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
             let qq33 := qq4 + (OAI.NumberTheory.HeckeWeil.Money.scale 1556480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
             let qq34 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + qq19 + qq33
             have qq35 := OAI.NumberTheory.HeckeWeil.Money.payScale 3584169804 6931 qq34 (qq20 + qq33) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24841880911524 _ qq20 _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24841880911524 _ _ qq19 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 24841880911524 _)))
             have qq36 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35840141560000 35841698040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have qq37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq14 _ qq36
             have qq38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ qq37
             have qq39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq33 _ qq38
             let qq40 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 71681839600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq14) + qq33
             have qq41 := OAI.NumberTheory.HeckeWeil.Money.payScale 3584169804 10000 qq34 qq40 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq39
             have qq42 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq35 qq41 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
             have qq43 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq32 qq42
             have qq44 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq12 qq43
             have qq45 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35845312030000 35836527570000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have qq46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq14 _ qq45
             have qq47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ qq46
             have qq48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq33 _ qq47
             let qq49 := OAI.NumberTheory.HeckeWeil.Money.scale 35845312030000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq14
             let qq50 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + qq49 + qq33
             have qq51 := OAI.NumberTheory.HeckeWeil.Money.payScale 3583652757 10000 qq50 qq40 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq48
             let qq52 := OAI.NumberTheory.HeckeWeil.Money.scale 24841880911524 1 + qq49 + qq33
             have qq53 := OAI.NumberTheory.HeckeWeil.Money.payScale 3583652757 6932 qq50 qq52 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24841880911524 _ _ qq33 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24841880911524 _ _ qq49 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 24841880911524 _)))
             have qq54 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq51 qq53 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
             have qq55 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35841698040000 3613990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have qq56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq14 _ qq55
             have qq57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24841880911524 1) _ qq56
             have qq58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq33 _ qq57
             let qq59 := qq21 + qq33
             have qq60 := OAI.NumberTheory.HeckeWeil.Money.payScale 190000 19021 qq59 qq52 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq58
             have qq61 := OAI.NumberTheory.HeckeWeil.Money.payScale 190000 4096 qq59 (qq21 + (qq4 + (OAI.NumberTheory.HeckeWeil.Money.scale 1556480000 (log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 778240000 qq33 _ qq21 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 778240000 _ _ qq4 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 778240000 _ _ _ _ qq23)))
             have qq62 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
             have qq63 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq60 qq61 qq62
             have qq64 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq54 qq63
             have qq65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
             have qq66 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
             have qq67 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq66 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
             have qq68 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq67 hB
             have qq69 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq65 qq68
             have qq70 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 778240000 qq5 _ qq21 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 778240000 _ _ qq4 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 778240000 _ _ _ _ qq28))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 778240000 qq5 _ qq21 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 778240000 qq4 _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 778240000 _))) qq69
             have qq71 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq2
             have qq72 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq65 qq68
             have qq73 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 20 qq72
             have qq77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 B) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq2)
             have qq78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 J) _ qq77
             have qq79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 B + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq2) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 J)
             have qq81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq2) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 B)
             have qq82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 J) _ qq81
             have qq83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 B) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq2)
             have qq84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 J) _ qq83
             have qq90 := fun (qq74 : qq2 < J) (qq75 : J ≤ B) => have qq80 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq78 qq79 qq74 :); have qq88 := (fun (qq76 : B < qq2) =>
               have qq85 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq82 qq84 qq76 :); have qq86 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq85 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ J B
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ J (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 J)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ B (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ B
               (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 B))) qq75) :); have qq87 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq80 qq86 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq87 :) :);
               (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq88 :)
             have qq91 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 20
             have qq92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19
             have qq93 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) qq92
             have qq94 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 19
             have qq95 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq93 qq94
             have qq96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq91 qq95
             have qq97 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr J) qq96
             have qq102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ qq9
             have qq103 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 778240000 40960000 (log B)
             have qq104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ qq103
             have qq105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq3 _ qq104
             have qq110 := fun (qq1 : ¬J ≤ B ^ 20) => have qq98 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq97 qq1 :); have qq99 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq98 :);
               have qq100 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq90 qq99 hJ' :); have qq101 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq71 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right B) qq73 qq100 :);
               have qq106 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq102 qq105 qq101 :); have qq107 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq70 qq106 :);
               have qq108 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq64 qq107 :); have qq109 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq44 qq108 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq109 :)
             exact Classical.byContradiction qq110))

end SAV.Auxiliary
