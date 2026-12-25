-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaFiniteness.Spec.Theta
import OAI.NumberTheory.ShaFiniteness.Spec.Closure
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# One field for all switches

Adapted from `ShaFiniteness.Spec.Stage`. Use the normal-closure and
trinomial lemmas of `ShaFiniteness.Spec`. There is no need for
a starter here since every request field will contain the base.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Real Filter
open Spec (Calm Opens batch batch_le batch_unram batch_bound)

/-- Status of one request field before combining fields. -/
structure Source (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (L : Amb) [NumberField L] : Prop where
  unram : Unram L p
  logdeg : log (Module.finrank ℚ L) ≤ u.P ^ 110
  disc : rdLog L ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ e : Pad q, localDiff L e ≤ u.L * √u.L

/-- Status of one request field inside the final common field. At each
prime where the request can possibly be involved, θ yields a uniformizer
and the different is controlled. -/
structure Ready (u : ParamV) (K : Amb) [NumberField K] (θ : ℂ)
    (L : Amb) [NumberField L] : Prop where
  le : L ≤ K
  disc : rdLog L ≤ u.P ^ 900
  protect : ∀ q, ¬Unram L q →
    Opens K q θ ∧ diffLog K q ≤ 2 * (log q.val + u.P ^ 110)

def Room (S : Finset Nat.Primes) (u : ParamV) : Prop :=
  (∑ _ ∈ S, 2 * (u.L * √u.L)) ≤ u.L ^ 2

set_option maxHeartbeats 4000000 in
lemma room (S : Finset Nat.Primes) (g : ℕ) : ∀ᶠ u in largeV g, Room S u := by
  (set_option backward.isDefEq.respectTransparency false in
   let q1 := Nat.cast (R := ℝ) (Finset.card S)
   have q2 := Tendsto.eventually (@ParamV.tendsto_L g) (@eventually_ge_atTop ℝ instPreorder (q1 ^ 4 :))
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q39 := log (q1 ^ 4)
   have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 163840000 (log q1)
   have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q39
   have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q71
   have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0))) _ q72
   have q77 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q1 4)
   have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q80
   let q84 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q85 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0)) + q84
   have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1) _ q92
   have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 245760000 81920000 (log 1)
   have q111 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204800000 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q121
   have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q129
   have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q130
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183370280000 491520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 327680000 163840000 (log 1)
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q151
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q161
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183452200000 409600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 204800000 (log 1)
   have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q161
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0))
   have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q84 _ q201
   have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q239 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q1 4
   have q240 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
   have q241 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q1) q240
   have q242 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q1 3
   have q243 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q241 q242
   have q244 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q239 q243
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204800000 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q323 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q1)
   have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q39) _ q330
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0))) _ q331
   have q366 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1
   have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q380
   have q390 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183452200000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182796840000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q398 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183478570000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182770470000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q406
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183288360000 190210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q426
   have q432 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q440 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q441 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q442 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q443 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q444 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q443 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q445 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q441 q444
   have q446 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q445 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q447 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q440 q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q447
   have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q71
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0))) _ q455
   let q461 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 245760000 40960000 (log 1)
   have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183288360000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q545 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q546 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q545 2
   have q552 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
   have q553 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q552
   have q559 := fun (q547 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q548 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q550 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q547 :); have q551 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q548 :); have q557 := (fun
     (q549 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q554 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q553 q549 :);
     have q555 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q551 q554 :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q550 q555 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q556 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q557 :)
   have q560 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q559 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q561 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q546 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q560
   have q570 : (∀ (q3 : ParamV), q1 ^ 4 ≤ ParamV.L q3 → Room S q3 :) := fun (q3 : ParamV) (q4 : (q1 ^ 4 ≤ ParamV.L q3 :)) => have q5 := (@congrArg _ Prop _ _ (fun _a => _a) (Room.eq_1 S q3) :);
     have q7 := (@Finset.sum_const Nat.Primes ℝ S instAddCommMonoid (2 * (ParamV.L q3 * √(ParamV.L q3))) :); have q8 := (@congrArg _ Prop _ _ (fun _a => _a ≤ ParamV.L q3 ^ 2 :) q7 :); have q9 := (@nsmul_eq_mul ℝ semiring.toNonAssocSemiring
     (Finset.card S) (2 * (ParamV.L q3 * √(ParamV.L q3))) :); have q10 := (@congrArg _ Prop _ _ (fun _a => _a ≤ ParamV.L q3 ^ 2 :) q9 :); let q12 := (Nat.cast (R := ℝ) (Finset.card S) * (2 * (ParamV.L q3 * √(ParamV.L q3))) :);
     let q13 := (log (Nat.cast (R := ℝ) (Param.r q3.base)) :); let q14 := (log q13 :); let q15 := (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 q14 :); let q16 := (OAI.NumberTheory.HeckeWeil.Money.scale 245760000 (log 1) + q15 :);
     let q17 := (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183370280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q16 :);
     let q18 := (OAI.NumberTheory.HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q17 :); let q19 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q13 :);
     let q20 := (√q19 :); let q21 := (log q20 :); let q22 := (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q21 :); let q23 := (q13 * q1 :); let q24 := (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log q23) :);
     let q25 := (q22 + (q24 + OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log q1)) :); let q26 := (log (q19 ^ 2) :); let q27 := (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q26 :); let q28 := (log q19 :); have q29 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 327680000 q28 :);
     have q30 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q29 :); have q31 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q30 :); have q32 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q31 :);
     let q33 := (q20 * q23 :); let q34 := (log q33 :); let q35 := (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q34 :); let q36 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0 * q33 :); let q37 := (log q36 :);
     let q38 := (q35 + OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q37 :); let q40 := (Nat.cast (R := ℝ) q3.base.t :); let q41 := (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q40 :); let q42 := (log q41 :);
     let q43 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q42 :); let q44 := (log q40 :); let q45 := (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q44 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) :); let q46 := (q43 + q45 + (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) :); let q47 := (q38 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) + q46 :);
     have q48 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q47 _ q32 :); let q49 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q28 :); let q50 := (OAI.NumberTheory.HeckeWeil.Money.scale 327680000 q28 + q27 + q25 :);
     let q51 := (q18 + q50 :); have q52 := (OAI.NumberTheory.HeckeWeil.Money.payScale 163840000 2 (q18 + (q49 + q27 + q25) + q47) (q51 + q47) q28 q48 :); have q53 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 q27 _ q49 q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 163840000 q26))) :);
     have q54 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q53 :); have q55 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q47 _ q54 :); have q56 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q55
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q26 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q19 2)) :); let q57 := (OAI.NumberTheory.HeckeWeil.Money.scale 327680000 q26 :); let q58 := (OAI.NumberTheory.HeckeWeil.Money.scale 204800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q57 :); let q59 := (q49 + q58 :); have q61 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q60 :);
     have q62 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q61 :); have q63 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q62 :); have q64 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q63 :);
     have q65 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q47 _ q64 :); let q66 := (q24 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q1) :); let q67 := (q22 + q66 :); let q68 := (q59 + q67 :); let q69 := (q18 + q68 :);
     have q70 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 4 (q69 + q47) (q18 + (q59 + q25) + q47) (log q1) q65 :); have q74 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q73 :);
     have q75 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q74 :); have q76 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q75 :); have q78 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q70 q76 q77 :);
     have q79 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q56 q78 :); have q82 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q81 :); have q83 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q82 :);
     let q86 := (q38 + q85 :); let q87 := (q86 + q46 :); have q88 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q87 _ q83 :);
     let q89 := (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q17 + q68 :); let q90 := (q89 + q87 :);
     have q91 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q90 (q69 + q87) 1 q88 :);
     have q94 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q93 :); have q95 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q94 :); have q96 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q87 _ q95 :);
     have q97 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 1 q90
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q17 + q68 + q87)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q96 :); have q98 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q91 q97
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) :);
     have q99 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q45 _ q43 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 _))) :); have q100 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q99 :);
     have q101 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q89 _ q100 :); have q102 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q96 q101 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _)) :);
     have q104 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q103 :); have q105 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183370280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q104 :);
     have q106 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q105 :);
     have q107 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q106 :); let q108 := (q43 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q44 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) :); let q109 := (q108 + (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) :); have q110 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q86 + q109) _ q107 :); have q112 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 81920000 _) q110 q111 :); have q113 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q102 q112 :); have q114 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q98 q113 :);
     have q115 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q79 q114 :); have q116 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 _ q85 q38 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 163840000 _ _ q84 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 163840000 _))) :); let q117 := (OAI.NumberTheory.HeckeWeil.Money.scale 327680000 (log 1) + q15 :);
     let q118 := (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183370280000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q117) + q68 :); have q119 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q116 :); let q120 := (q38 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0)) + q84) :); have q123 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q122 :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q123 :);
     have q125 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q124 :); let q126 := (q120 + (q108 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) :); let q127 := (q118 + q126 :); have q128 := (OAI.NumberTheory.HeckeWeil.Money.payScale 163840000 1 (q118 + (q120 + q109)) q127 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q125 :); have q132 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q131 :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q132 :);
     have q134 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q133 :); have q135 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q128 q134 :); have q136 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q119 q135
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 199 24 1 7 rfl)) :); have q138 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q137 :);
     have q139 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q138 :);
     have q140 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q139 :); have q141 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q140 :); have q142 := (OAI.NumberTheory.HeckeWeil.Money.payScale 163840000 3 q127
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183861800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q117) + q68 + q126) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q141 :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q143 :);
     have q145 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183861800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q144 :); have q146 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q145 :);
     have q147 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q146 :); have q148 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q147 :); have q149 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q142 q148 :);
     have q150 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q134 q149 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl)) :);
     have q153 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q152 :); have q154 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q153 :);
     let q155 := (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183861800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 491520000 (log 1) + q15)) :); let q156 := (q155 + q68 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q154 :);
     let q158 := (q120 + (q108 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) :); have q159 := (OAI.NumberTheory.HeckeWeil.Money.payScale 204800000 1
     (q156 + q158) (q156 + (q120 + (q108 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q157 :);
     have q163 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q162 :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q163 :); have q165 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q164 :);
     have q166 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 q165 :); have q167 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 204800000 q58 _ q49 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204800000 _ _ q57 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 204800000 204800000 _))) :); have q168 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q167 :);
     have q169 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q168 :); have q170 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q169 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)) :); have q171 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q150 q170 :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q136 q171 :);
     let q173 := (OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q57 :); let q174 := (q49 + q173 :); let q175 := (q174 + q67 :);
     let q177 := (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log 1) + q15 :); have q178 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q176 :); have q179 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q178 :);
     have q180 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _ q179 :); have q181 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q180 :);
     let q182 := (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183452200000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q177) :); let q183 := (q182 + q175 :); have q184 := (OAI.NumberTheory.HeckeWeil.Money.payScale 204800000 2 (q183 + q158)
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183861800000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q177) + q175 + q158) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q181 :); have q186 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q185 :);
     have q187 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183861800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q186 :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q187 :);
     have q189 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _ q188 :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q189 :); have q191 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q184 q190 :);
     have q193 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q192 :); have q194 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q193 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q183 _ q194 :);
     have q196 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q191 q195 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)) :);
     let q197 := (q108 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) :); have q198 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0)) + q84) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 _ _ q35 q37
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 163840000 q37)) :); have q199 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _ q198 :); have q200 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q183 _ q199 :);
     let q203 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q37 :); let q204 := (q35 + q203 :); have q205 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q204 _ q202 :);
     have q206 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _ q205 :); have q207 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q183 _ q206 :); have q208 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 163840000 q204 _ q85 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 163840000 q35 _ q203 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 163840000 q34))) :);
     have q209 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q183 _ q208 :); have q210 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q207 q209 :); have q212 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co sqrt _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q13) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q13 _)) :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q13) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q13 _)) q212 :); have q214 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q213 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q13 q20) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q13 q20))) :); have q215 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q211 q214 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q215
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass' _ _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1 0 99 0 199 0 rfl) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _))) :); have q217 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q1) q216 :); have q218 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q1 _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q36 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q33 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q20 q13 q1))) :); have q219 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q217 q218 :); have q220 := (OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L q3) 2 :);
     have q221 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q13) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q13 _)) q211 :);
     have q222 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q19 1 :); have q223 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q221 q222 :); have q224 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _
     ((q13 * 100) ^ Nat.cast (R := ℝ) 2 :) _ q220 q223 :); have q225 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q12 _ _ _ q219 q224 :); have q232 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 _ q67 q174 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 163840000 _ q22 q66 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 163840000 q21))) :);
     let q233 := (OAI.NumberTheory.HeckeWeil.Money.scale 327680000 q34 + q203 + q85 + q197 :); have q234 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q232 :); have q235 := (OAI.NumberTheory.HeckeWeil.Money.payScale 81920000 2
     (q182 + (q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q21 + q66)) + q233) (q183 + q233) q21 q234 :); have q236 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q21 + q66) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 q49 _ q173 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q28)) :); have q237 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q236 :);
     have q238 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q237 :); have q245 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (ParamV.L q3) _ _ q244 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q13) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q13 _)) :); have q246 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q245 q4 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q1 2) q246 :); have q248 := (OAI.NumberTheory.HeckeWeil.Money.DB.sqrtLog _ q247 :); have q249 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q248 :);
     have q250 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q235 q238 q249 :); let q255 := (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q28 + q173 :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 163840000 _ q22 q66 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 163840000 q21)) :); have q257 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q256 :);
     let q258 := (q204 + q85 :); let q259 := (q258 + q197 :); have q260 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q257 :); have q261 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 q66 _ q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 163840000 q24 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 163840000 _))) :);
     have q262 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q261 :); have q263 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q262 :); have q264 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q260 q263 :);
     have q267 := (OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 199 0 q33 :); have q272 := (fun (q265 : 0 < q36) => have q270 := (fun (q266 : q33 ≤ 0) => have q268 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q267 q266 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q268 q265 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q270 :) :); have q277 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 204800000 163840000 q14 :);
     have q278 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log 1)) _ q277 :); have q279 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183452200000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q278 :);
     have q280 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q279 :); have q281 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (q255 + q67) _ q280 :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q281 :); have q283 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q282
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 163840000 _ _ q259 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 q67 q25 q255 _ q62))) :); have q291 := (fun
     (q284 : 0 < q33) (q285 : 0 ≤ q20) => have q289 := (fun (q286 : q23 ≤ 0) => have q287 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q285 q286 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q287 q284 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q289 :) :); have q297 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q296 :); have q298 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q28) _ q297 :); have q299 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q298 :); let q300 := (OAI.NumberTheory.HeckeWeil.Money.scale 286720000
     (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q14 :); let q301 := (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183452200000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q300 :);
     let q302 := (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q301 :);
     have q303 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q299 :); have q304 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q303 :);
     have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 204800000 q14 :); have q306 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log 1)) _ q305 :);
     have q307 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183452200000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q306 :); have q308 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q307 :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (q255 + q25) _ q308 :); have q310 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q309 :); have q311 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q304 q310 :);
     have q312 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204800000 _ _ q25 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204800000 _ _ q58 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 204800000 q28))) :); have q313 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q312 :); have q314 := (OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q13 :);
     have q322 := (fun (q315 : 0 < q23) (q316 : 0 ≤ q1) => have q320 := (fun (q317 : q13 ≤ 0) => have q318 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q317 q316 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q318 q315 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q320 :) :); have q333 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q204 _ q332 :);
     let q334 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 q44 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (q43 + q334 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q333 :);
     let q336 := (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 q28 + q58 + q25 :); let q337 := (q302 + q336 :); have q338 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ q335 :);
     have q339 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q334 _ q43 q44
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ q44 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q44))) :); have q340 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q258 _ q339 :);
     have q341 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ q340 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q338 q341 :); let q343 := (q204 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 199 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q39 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) :);
     have q344 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q43 _ q334 q42
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q42)) :); have q345 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q344 :); have q346 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ q345 :);
     let q348 := (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q40) :); have q353 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q348 :); have q354 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 q41) _ q353 :); have q355 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q13) _ q354 :);
     have q356 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q348) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q41) :); have q357 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 q13) _ q356 :); have q364 := (fun (q347 : q348 = q41) (q349 : 0 < q13) (q350 : q13 ≤ q348) => have q352 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q347 :);
     have q358 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q355 q357 q352 :); have q359 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q358 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q13
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q13)) q349) :); have q362 := (fun (q351 : q41 ≤ 0) =>
     have q360 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q41 q356) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q351)
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q13 q348 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q13)) q355 q350) :);
     have q361 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q359 q360 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q361 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q362 :) :);
     have q365 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q40 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q365
     (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q366) :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q40 q366 :); have q369 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (R := ℝ) (Param.r q3.base)) :);
     have q370 := (OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q3.base.t :); have q371 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q370 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q40 q40 q211 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q40))) :);
     have q372 := (OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q369 q371 :); have q373 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q372 (Param.r_eq q3.base) :);
     have q374 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q368 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q373) :); have q375 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q373 :);
     have q376 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q374 q375 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q301 _ q381 :); have q383 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q382 :);
     let q384 := (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q42 :); let q385 := (q384 + q334 :); let q386 := (q343 + (q385 + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) :); have q387 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _ q383 :);
     let q388 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q301 + q336 + q386 :);
     have q389 := (OAI.NumberTheory.HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018279684 6931 q388 (q337 + q386) 1 q387 :);
     have q391 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q390 :); have q392 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q391 :);
     have q393 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q392 :); have q394 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _ q393 :);
     let q395 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000366249040000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q300) + q336 + q386 :);
     have q396 := (OAI.NumberTheory.HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018279684 10000 q388 q395 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q394 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q389 q396 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower :);
     have q399 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q398 :); have q400 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q399 :);
     have q401 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q400 :); have q402 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _ q401 :);
     let q403 := (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183478570000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q300 :);
     let q404 := (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q403 + q336 + q386 :);
     have q405 := (OAI.NumberTheory.HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018277047 10000 q404 q395 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q402 :); have q408 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q403 _ q407 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q408 :);
     have q410 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _ q409 :);
     let q411 := (OAI.NumberTheory.HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q403 + q336 + q386 :);
     have q412 := (OAI.NumberTheory.HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018277047 6932 q404 q411 1 q410 :);
     have q413 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q405 q412 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper :); have q414 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q397 q413 :);
     have q418 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q417 :); have q419 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q418 :);
     have q420 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q419 :); have q421 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q386 _ q420 :);
     let q422 := (OAI.NumberTheory.HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183288360000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q300) :); let q423 := (q422 + q336 :); let q424 := (q423 + q386 :); have q425 := (OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q424 q411 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q421 :); have q428 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q385 _ q427 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q428 :);
     have q430 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q423 _ q429 :); have q431 := (OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q424 (q423 + (q343 + (q385 + (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q430 :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q425 q431 q432 :);
     have q434 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q334 q384 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 _))) :); have q435 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q434 :);
     have q436 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q423 _ q435 :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q45 q384 q44 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ q44
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q44))) :); have q438 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q437 :); have q439 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q423 _ q438 :);
     have q449 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q40 :); have q450 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q448 q449 :); have q451 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q450
     (Param.t_big q3.base) :); have q452 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) q451 :); have q453 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q436 q439 q452 :);
     let q454 := (q384 + q45 + (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) :);
     have q457 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q204 _ q456 :); have q458 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q454 _ q457 :); have q459 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q423 _ q458 :);
     have q460 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q25 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q58 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 40960000 q28))) :); let q462 := (q204 + q461 + q454 :); have q463 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q462 _ q460 :); have q471 := (fun (q464 : 0 < q23)
     (q465 : 0 ≤ q13) => have q469 := (fun (q466 : q1 ≤ 0) => have q467 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q465 q466 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q467 q464 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q469 :) :); have q478 := (fun (q472 : 0 ≤ q19) => have q476 := (fun (q473 : q13 < 0) => have q474 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.neg q314 q473 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q474 q472 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q476 :) :); have q479 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q478 q247 :);
     have q486 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 163840000 q26 :); have q487 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q486 :); have q488 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 327680000 q28) _ q487 :);
     have q489 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q488 :); have q490 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ q489 :); have q491 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q462 _ q490 :);
     have q492 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q461 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 q203 _ q35 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 163840000 q37)) :);
     have q493 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q454 _ q492 :); let q494 := (q422 + q50 :); have q495 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q494 _ q493 :); let q497 := (q38 + q461 :);
     have q498 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q42 :); have q499 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q498 :); have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q499 :);
     have q501 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q497 _ q500 :); have q502 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q494 _ q501 :);
     have q503 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 163840000 40960000 q14 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log 1)) _ q503 :);
     have q505 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183288360000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q504 :); have q506 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q505 :);
     have q507 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q506 :); let q508 := (q497 + q46 :); have q509 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q508 _ q507 :);
     have q510 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q41 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q13 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 q348) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q41) :); have q516 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q13) _ q515 :);
     have q517 := (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q348 :); have q518 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q41) _ q517 :);
     have q519 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q13) _ q518 :); have q525 := (fun (q512 : q348 = q41) (q513 : q348 ≤ q13) =>
     have q520 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q516 q519 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q512) :); have q523 := (fun (q514 : q13 < q41) => have q521 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q348 q13 q519 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q13)) q513) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q13 q41
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q13)) q516 q514) :); have q522 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q520 q521 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q522 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q523 :) :); have q526 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q368 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q373) :);
     have q527 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q525 q367 q526 :); have q531 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q530 :); have q532 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183288360000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q531 :);
     have q533 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q532 :);
     have q534 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q533 :); have q535 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q508 _ q534 :); have q537 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q536 :);
     have q538 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q537 :);
     have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q538 :); have q540 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q508 _ q539 :); have q541 := (OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126696489804 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183288360000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q16) + q50 + q508) (q51 + q508) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q540 :); have q542 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q461 _ q38 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q330))) :);
     have q543 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q542 :); have q544 := (OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q541 q543 :);
     have q562 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535 q544 q561 :); have q568 := (fun (q11 : (¬q12 ≤ ParamV.L q3 ^ 2 :)) => have q226 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q225 q11 :);
     have q227 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q226 :); have q228 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q19 1) q227 :);
     have q229 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q228 :); have q230 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q229 :); have q231 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q200 q210 q230 :);
     have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q231 q250 :); have q252 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q196 q251 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q172 q252 :);
     have q254 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q115 q253 :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q272 q228 :); have q274 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q273 :);
     have q275 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q274 :); have q276 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 163840000 _ q233 _ q34 q208) q264 q275 :);
     have q292 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q291 q273 (sqrt_nonneg q19) :); have q293 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q292 :); have q294 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q293 :);
     have q295 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q263 q283 q294 :); have q324 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q322 q292 q323 :); have q325 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q314 q324 :);
     have q326 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q325 :); have q327 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q311 q313 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q326) :);
     have q328 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q295 q327 :); have q329 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q276 q328 :); have q377 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q364 q367 q324 q376 :);
     have q378 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q377 :); have q379 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q346 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q378) :);
     have q415 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q379 q414 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q329 q415 :); have q480 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q471 q292 q479 :);
     have q481 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 4 q480 :); have q482 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q481 q246 :); have q483 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q459 q463 q482 :);
     have q484 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q453 q483 :); have q485 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q433 q484 :); have q496 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q491 q495
     (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ q36 (@OAI.NumberTheory.HeckeWeil.Money.DB.evenPos q19 2 q325) q227) :); have q528 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q510 _ _ _ q511 q377 q527 :);
     have q529 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q502 q509 q528 :); have q563 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q529 q562 :); have q564 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q496 q563 :);
     have q565 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q485 q564 :); have q566 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q416 q565 :); have q567 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q254 q566 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q567 :) :); have q569 := (Eq.mpr (id q8) (Eq.mpr (id q10) (Classical.byContradiction q568)) :); (Eq.mpr (id q5) q569 :)
   have q571 := @id (∀ (a : ParamV), a ∈ {x | x ∈ {x | q1 ^ 4 ≤ ParamV.L x} → x ∈ {x | Room S x}} :) q570
   exact mp_mem q2 (@univ_mem' _ (largeV g) _ q571))

attribute [local instance] pads

variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes}

/-- Combine all request fields and adjoin the unit parameter θ.
Conclusions hold even after passing to a larger field with no new
ramification at specified primes T. -/
lemma launch (hr : Room S u)
    {ι : Type} [Finite ι] [Nonempty ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (h : ∀ i, Source S u p (L i)) :
    ∃ (K₁ : Amb) (_ : NumberField K₁) (_ : IsGalois ℚ K₁)
      (T : Finset Nat.Primes) (θ : ℂ),
      (∀ i, L i ≤ K₁) ∧ p ∈ T ∧ θ ∈ K₁ ∧
      (∀ q (e : Pad q), ‖e θ‖ = 1) ∧ (∀ g : AutC, ‖g θ‖ ≤ exp 1) ∧
      ∀ (K : Amb) [NumberField K], (∀ q ∈ T, Calm K₁ K q) →
        Unram K p ∧ (∑ q ∈ S, diffLog K q) ≤ u.L ^ 2 ∧ ∀ i, Ready u K θ (L i) := by
  classical
  let i₀ : ι := Classical.ofNonempty
  let M := batch (L i₀) L
  have le (i) : L i ≤ M := batch_le ..
  obtain ⟨U, hU⟩ := out_finset (cofinite_unram M)
  let T := insert p (S ∪ U)
  have hp : p ∈ T := Finset.mem_insert_self ..
  obtain ⟨K₁, _, _, θ, h₁, hθ, hu, ha, ht⟩ := Spec.theta M T
  refine ⟨K₁, inferInstance, inferInstance, T, θ, fun i => (le i).trans h₁,
    hp, hθ, hu, ha, ?_⟩
  intro K _ hc
  have cost {q : Nat.Primes} (hq : q ∈ T) {r : ℝ}
      (hr : ∀ i, ∀ e : Pad q, localDiff (L i) e ≤ r) : diffLog K q ≤ 2 * r :=
    (hc q hq).cost.trans ((ht q hq).1.cost.trans (batch_bound _ _ (hr i₀) hr))
  refine ⟨?_, ?_, fun i => ⟨(le i).trans (h₁.trans (hc p hp).le), (h i).disc, ?_⟩⟩
  · exact (hc p hp).unram <| (ht p hp).1.unram <|
      batch_unram _ _ (h i₀).unram (fun i => (h i).unram)
  · exact le_trans (Finset.sum_le_sum fun q hq =>
      cost (by simp [T, hq]) (fun i => (h i).exc q hq)) hr
  · intro q hn
    have hqU : q ∈ U := by
      by_contra hq
      exact hn (Pads.unram_mono (le i) (hU q hq))
    have hq : q ∈ T := by simp [T, hqU]
    exact ⟨(hc q hq).opens (ht q hq).2, cost hq (fun j e =>
      (Pads.localDiff_bound ..).trans (add_le_add le_rfl (h j).logdeg))⟩

end SAV.Bridge
