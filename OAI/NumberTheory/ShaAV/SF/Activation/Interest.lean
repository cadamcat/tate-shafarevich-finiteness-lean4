-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Activation.Interest

/- Modified from ShaFiniteness.Activation.Interest; see also credits in ShaFiniteness. -/

/-!
# Summing ramification errors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC ParamV Filter
open scoped BigOperators

namespace Activation
open Classical

variable {u : ParamV} {D : ActDataV u}
variable {M : Type} (q : ℚ) (S : SwitchV D.arena M)

def fringeV (u : ParamV) (q : ℚ) := scale q / u.P ^ (2*A)

def interestV (v : FinPlace D.K) :=
  6 * diffLog D.K v.1 *
    (if v.1 ∈ D.arena.exc then 5*C0 * scale q
     else if D.arena.Hot v.1 ∧ S.Involved v.2 then fringeV u q else 0)

lemma interest_excV {v} (h : v.1 ∈ D.arena.exc) :
    interestV q S v = 6 * diffLog D.K v.1 * (5*C0 * scale q) := by
  rw [interestV, if_pos h]

lemma interest_unramV {v} (h : Unram D.K v.1) :
    interestV q S v = 0 := by
  rw [interestV, h.diffLog_eq, mul_zero, zero_mul]

lemma interest_hotV {v} (h : D.arena.Hot v.1) :
    interestV q S v = 6 * diffLog D.K v.1 * (if S.Involved v.2 then fringeV u q else 0) := by
  simp [interestV, h.1, h]

def interestAV (D : ActDataV u) (r) := if r ∈ D.arena.exc then diffLog D.K r else 0

def interestBV (r) := if D.arena.Hot r then
    diffLog D.K r * 𝔼 v : FinEmb D.K r, (if S.Involved v then (1 : ℝ) else 0)
  else 0

lemma expect_interestV (r) :
    (𝔼 v : FinEmb D.K r, interestV q S ⟨r,v⟩) =
      6 * interestAV D r * (5*C0 * scale q) + 6 * interestBV S r * fringeV u q := by
  by_cases h : D.arena.Hot r
  · simp only [interestV, interestAV, interestBV, if_neg h.1, h, true_and, if_true,
      mul_zero, zero_mul, zero_add]
    rw [← mul_assoc, Finset.mul_expect, Finset.expect_mul]
    exact Finset.expect_congr rfl fun _ _ => by split <;> ring
  · simp [interestV, interestAV, interestBV, h]

lemma interest_sumV (I : Finset Nat.Primes) :
    ∑ v ∈ D.script.patch I, D.script.wt v * interestV q S v ≤ scale q * u.L ^ 3 := by
  have ha : ∑ r ∈ I, interestAV D r ≤ u.L ^ 2 := by
    unfold interestAV
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => diffLog_nonneg ..)).trans D.arena.exc_cost
  have hb : ∑ r ∈ I, interestBV S r ≤ u.P ^ A := by
    unfold interestBV
    rw [← Finset.sum_filter]
    refine le_of_eq_of_le ?_
      (S.light (I.filter D.arena.Hot) (fun _ h => (Finset.mem_filter.mp h).2))
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg ((diffLog D.K r) * ·) (Finset.expect_congr rfl fun v _ => ?_)
    by_cases h : S.Involved v
    · exact (if_pos h).trans (if_pos (show ∃ i σ τ, _ from h)).symm
    · exact (if_neg h).trans (if_neg (show ¬∃ i σ τ, _ from h)).symm
  rw [D.script.patch_sum]
  simp_rw [expect_interestV, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  refine le_trans (b := 6 * u.L ^ 2 * (5*C0 * scale q) + 6 * u.P ^ A * fringeV u q) ?_ ?_
  · gcongr <;> (first
                | (set_option backward.isDefEq.respectTransparency false in
                   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                   have qq4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                   have qq5 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                   have qq6 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                   have qq7 := HeckeWeil.Money.NormLemma.tr _ _ _ qq4 (HeckeWeil.Money.NormLemma.tr _ _ _ qq5 qq6)
                   have qq8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq7
                   have qq9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq8
                   have qq10 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                   have qq11 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq9 qq10)
                   have qq12 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) qq11
                   have qq13 := HeckeWeil.Money.NormLemma.qp_mul 4 0 99999999999999999999 0 499999999999999999999 0 rfl
                   have qq14 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq12 qq13) (HeckeWeil.Money.NormLemma.rr (scale q))
                   have qq15 := HeckeWeil.Money.Translate.r_le _ (5 * C0 * scale q) _ _ (HeckeWeil.Money.NormLemma.rr 0) qq14
                   have qq18 := fun (qq1 : ¬0 ≤ 5 * C0 * scale q) => have qq16 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq15 qq1) :);
                     (HeckeWeil.Money.badPair _ _ (@HeckeWeil.Money.DB.Same.pos _ _ (@HeckeWeil.Money.DB.scaleSame 499999999999999999999 0 _) (@scale_pos q)) (HeckeWeil.Money.relax _ _ qq16) :)
                   exact byContradiction qq18)
                | (set_option backward.isDefEq.respectTransparency false in
                   let qq3 := P u ^ 4000
                   let qq4 := scale q
                   have qq9 := fun (qq2 : qq3⁻¹ * qq4 < 0) (qq5 : 0 ≤ qq3⁻¹) => have qq8 := (fun (qq6 : 0 ≤ qq4) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq5 qq6) qq2 :); (HeckeWeil.Money.refuteLe _ _ qq8 :)
                   have qq10 := HeckeWeil.Money.Translate.rdiv qq4 (P u ^ (2 * A) :)
                   have qq11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                   have qq12 := HeckeWeil.Money.NormLemma.qp_mul 1 0 1999 0 3999 0 rfl
                   have qq13 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq11 qq12)
                   have qq14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) qq13
                   have qq15 := HeckeWeil.Money.NormLemma.tr _ _ _ qq14 (HeckeWeil.Money.NormLemma.rpnat (P u) 3999)
                   have qq16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (2 * A)) qq15
                   have qq17 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq16)
                   have qq18 := HeckeWeil.Money.NormLemma.tr _ _ _ qq17 (HeckeWeil.Money.NormLemma.ticomm qq4 (qq3⁻¹))
                   have qq19 := HeckeWeil.Money.Translate.r_le _ (fringeV u q) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ qq10 qq18)
                   have qq21 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq3) (HeckeWeil.Money.DB.evenNN (P u) 2000)
                   have qq23 := fun (qq1 : ¬0 ≤ fringeV u q) => have qq20 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq19 qq1) :);
                     (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ qq9 qq20 qq21) (HeckeWeil.Money.relax _ _ (scale_pos q)) :)
                   exact byContradiction qq23))
  · (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
     let qq4 := scale q
     let qq5 := 6 * L u ^ 2 * (5 * C0 * qq4) + 6 * P u ^ A * fringeV u q
     let qq6 : ℝ := Nat.cast (Param.r u.base)
     let qq7 := Real.log qq6
     have qq16 := fun (qq8 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq9 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq11 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq8 :);
       have qq12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq9 :); have qq15 := (fun (qq10 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq13 := (HeckeWeil.Money.stepTL _ _ _ qq12
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq10) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ qq11 qq13) :) :); (HeckeWeil.Money.refuteLe _ _ qq15 :)
     have qq17 := HeckeWeil.Money.protectCut _ qq16 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq19
     have qq21 := HeckeWeil.Money.NormLemma.tr _ _ _ qq20 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq21
     let qq23 : ℝ := Nat.cast u.base.t
     have qq24 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq22) (HeckeWeil.Money.NormLemma.rr qq23)
     have qq25 := HeckeWeil.Money.Translate.yes _ _ qq24 (Param.t_big u.base)
     have qq26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq25
     let qq28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq23)
     let qq29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq23
     have qq32 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq28) _ (HeckeWeil.Money.payLeaf 0 1 qq29)
     have qq33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ qq32
     have qq34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq29) _ (HeckeWeil.Money.payLeaf 1 1 qq28)
     have qq35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ qq34
     have qq40 := fun (qq27 : qq28 = qq29) (qq30 : qq28 ≤ qq7) => have qq36 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq33 qq35 (HeckeWeil.Money.flipEq _ _ qq27) :); have qq39 := (fun (qq31 : qq7 < qq29) =>
       have qq37 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq28 qq7 qq35 (@HeckeWeil.Money.payLeft 1 _ _ _ qq7 (@HeckeWeil.Money.payLeaf 1 1 qq7)) qq30) (@HeckeWeil.Money.payLt 0 _ _ _ qq7 qq29
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq7 (@HeckeWeil.Money.payLeaf 1 1 qq7)) qq33 qq31) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq36 qq37) :) :); (HeckeWeil.Money.refuteLt _ _ qq39 :)
     have qq41 := HeckeWeil.Money.NormLemma.ticomm qq23 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq42 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq43 := HeckeWeil.Money.DB.rpPos _ qq23 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq23 qq23
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq23)))
     have qq45 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) qq44
     have qq46 := HeckeWeil.Money.Translate.yes _ _ qq45 (Param.r_eq u.base)
     have qq47 := HeckeWeil.Money.DB.logPosLe _ _ qq43 (HeckeWeil.Money.flipEq _ _ qq46)
     have qq48 := HeckeWeil.Money.protectCut _ qq40 (HeckeWeil.Money.DB.rpLog _ _ _ qq41 qq42) qq47
     have qq49 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq7) (HeckeWeil.Money.DB.mulPP _ _ qq17 qq26) qq48
     let qq51 := HeckeWeil.Money.NormLemma.qp 99 0 * qq7
     have qq55 := fun (qq50 : qq51 ≤ 0) => have qq54 := (fun (qq52 : 0 < qq7) => have qq53 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq7) qq52 :); (HeckeWeil.Money.absurdLt _ _ qq53 qq50 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq54 :)
     let qq57 := qq51 ^ 3
     have qq61 := fun (qq56 : qq57 ≤ 0) => have qq60 := (fun (qq58 : 0 < qq51) => have qq59 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq51 1) qq58 :); (HeckeWeil.Money.absurdLt _ _ qq59 qq56 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq60 :)
     let qq63 := qq57 * qq4
     have qq68 := fun (qq62 : qq63 ≤ 0) (qq64 : 0 < qq4) => have qq67 := (fun (qq65 : 0 < qq57) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq65 qq64) qq62 :); (HeckeWeil.Money.refuteLt _ _ qq67 :)
     let qq70 := HeckeWeil.Money.scale 1 qq51
     let qq71 := HeckeWeil.Money.scale 100 qq7
     let qq73 := Real.log (qq6 ^ 100)
     let qq74 := Real.log (P u)
     let qq77 := Real.log qq7
     let qq78 := HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq77
     let qq79 := Real.log qq74
     let qq80 := qq51 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
     let qq81 := Real.log qq80
     let qq82 := qq51 ^ 2
     let qq83 := qq4 * qq82
     let qq84 := HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0 * qq83
     let qq85 := Real.log qq84
     let qq86 := Real.log qq83
     let qq87 := Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) + qq86
     let qq88 := Real.log qq4
     let qq89 := Real.log qq82
     let qq90 := qq88 + qq89
     let qq91 := HeckeWeil.Money.scale 1000000 qq81
     let qq92 := Real.log qq51
     let qq93 := HeckeWeil.Money.scale 1000001 qq92
     let qq94 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq77
     let qq95 := Real.log qq63
     let qq96 := Real.log qq57
     let qq97 := qq96 + qq88
     let qq98 := P u ^ 4000
     let qq99 := qq98⁻¹ * (P u ^ 2000 * qq4)
     let qq100 := HeckeWeil.Money.NormLemma.qp 5 0 * qq99
     let qq101 := Real.log qq100
     let qq102 := Real.log qq99
     let qq103 := Real.log (HeckeWeil.Money.NormLemma.qp 5 0) + qq102
     let qq104 := Real.log qq98⁻¹
     let qq105 := Real.log (P u ^ 2000 * qq4)
     let qq106 := qq104 + qq105
     let qq107 := Real.log (P u ^ 2000)
     let qq108 := qq107 + qq88
     let qq109 := qq84 + qq100
     let qq110 := Real.log qq98
     let qq111 := HeckeWeil.Money.scale 2 qq92
     let qq112 := HeckeWeil.Money.scale 3 qq92
     let qq113 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq85
     let qq124 := Real.log qq23
     let qq155 := HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 qq77
     let qq156 := HeckeWeil.Money.scale 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999053211863603900416 (Real.log 1) + qq155
     have qq157 := HeckeWeil.Money.payLeaf 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 629145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000028088444713734144 qq92
     have qq158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq157
     have qq159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq158)
     let qq160 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq96
     let qq161 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq88
     let qq162 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq95 + qq161
     let qq163 := qq160 + qq162
     let qq164 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq86
     let qq165 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq89 + qq164
     let qq166 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq85
     let qq167 := qq166 + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))
     let qq168 := qq163 + (qq165 + qq167)
     let qq169 := Real.log qq29
     let qq170 := HeckeWeil.Money.scale 9363799142989824 qq124
     let qq171 := HeckeWeil.Money.scale 9363799142989824 qq169 + qq170
     let qq172 := HeckeWeil.Money.scale 9363799142989824 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq171
     let qq173 := HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 qq79
     let qq174 := HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 qq81
     let qq175 := qq173 + qq174
     let qq176 := qq175 + (HeckeWeil.Money.scale 9363799142989824 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let qq177 := qq172 + qq176 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq178 := HeckeWeil.Money.payLeft _ _ _ qq177 _ (HeckeWeil.Money.payLeft _ _ _ qq168 _ qq159)
     let qq179 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq156 + (HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 qq92 + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176
       (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))
     let qq180 := HeckeWeil.Money.scale 209715829145599999999999999999999999999999999999999999999999999999999999999999999999999999999999999034486233794744320 qq92 + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176
       (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq181 := qq156 + qq180
     let qq182 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq181 + qq168
     have qq183 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 3 (qq179 + qq168 + qq177) (qq182 + qq177) qq92 qq178
     have qq184 := HeckeWeil.Money.payLeft _ _ _ (qq165 + qq167) _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq160 _ qq162 qq96
       (@HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq96))
     have qq185 := HeckeWeil.Money.payLeft _ _ _ qq177 _ (HeckeWeil.Money.payRight _ _ _ qq179 _ qq184)
     let qq187 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 qq96 + qq162
     have qq188 := HeckeWeil.Money.payRight _ _ _ qq187 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ qq165 qq167 qq89
       (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ qq164 qq89
       (@HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq89)))
     have qq189 := HeckeWeil.Money.payLeft _ _ _ qq177 _ (HeckeWeil.Money.payRight _ _ _ qq179 _ qq188)
     have qq190 := HeckeWeil.Money.payLeaf 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 qq92
     have qq191 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq190
     have qq192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq191)
     let qq193 := HeckeWeil.Money.scale 0 qq89
     let qq194 := qq193 + qq164
     let qq195 := qq187 + (qq194 + qq167)
     have qq196 := HeckeWeil.Money.payLeft _ _ _ qq177 _ (HeckeWeil.Money.payLeft _ _ _ qq195 _ qq192)
     let qq197 := HeckeWeil.Money.scale 209715619430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999025123418890166272 qq92
     let qq198 := qq197 + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq199 := qq156 + qq198
     let qq200 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq199 + qq195 + qq177
     have qq201 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 2 (qq179 + qq195 + qq177) qq200 qq92 qq196
     have qq203 := HeckeWeil.Money.payLeaf 0 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq204 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq203
     have qq205 := HeckeWeil.Money.payLeft _ _ _ qq195 _ (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq204)
     let qq206 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq199 + qq195
     let qq207 := qq206 + qq177
     have qq208 := HeckeWeil.Money.payScale 9363799142989824 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq207 qq200 1 (HeckeWeil.Money.payLeft _ _ _ qq177 _ qq205)
     have qq209 := HeckeWeil.Money.payLeaf 9363799142989824 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq210 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq209
     have qq211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq210
     have qq212 := HeckeWeil.Money.payLeft _ _ _ qq195 _ (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq211)
     have qq213 := HeckeWeil.Money.payScale 9363799142989824 1 qq207 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 18727598285979648
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq199 + qq195 + qq177) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ qq177 _ qq212)
     have qq216 := HeckeWeil.Money.payLeaf 9363799142989824 9363799142989824 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq216
     have qq218 := HeckeWeil.Money.payRight _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq175 _ qq217)
     have qq219 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq218
     have qq221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999043848064460910592 _ qq156 qq198 _
       (@HeckeWeil.Money.payLeft 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999043848064460910592 _ _ qq155 _
       (@HeckeWeil.Money.payLeaf 9363799142989824 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999043848064460910592 _)))
     let qq222 := qq172 + (qq175 + (HeckeWeil.Money.scale 18727598285979648 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq223 := HeckeWeil.Money.payLeft _ _ _ qq222 _ (HeckeWeil.Money.payLeft _ _ _ qq195 _ qq221)
     have qq225 := HeckeWeil.Money.payRight _ _ _ qq187 _ (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ qq167 qq194 _
       (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ qq166 _
       (@HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _)))
     let qq226 := HeckeWeil.Money.scale 9363799142989824 (Real.log 1) + qq155 + qq198
     let qq227 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq226
     have qq228 := HeckeWeil.Money.payLeft _ _ _ qq222 _ (HeckeWeil.Money.payRight _ _ _ qq227 _ qq225)
     have qq229 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18727598285979648 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq229
     have qq231 := HeckeWeil.Money.payRight _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq175 _ qq230)
     have qq232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq231
     let qq233 := qq166 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))
     let qq234 := qq194 + qq233
     let qq235 := qq187 + qq234
     let qq236 := qq227 + qq235
     let qq237 := qq172 + (qq175 + (HeckeWeil.Money.scale 18727598285979648 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
     let qq238 := qq237 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq239 := qq236 + qq238
     have qq240 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 1 (qq236 + qq222) qq239 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
       (HeckeWeil.Money.payRight _ _ _ qq236 _ qq232)
     have qq241 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))
     have qq242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ qq241
     have qq243 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq242
     have qq244 := HeckeWeil.Money.payRight _ _ _ qq236 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq243)
     have qq246 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))
     have qq247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ qq246
     have qq248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq247
     have qq249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq248
     have qq250 := HeckeWeil.Money.payRight _ _ _ qq236 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq249)
     let qq251 := qq237 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq252 := qq236 + qq251
     have qq253 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 1 qq239 qq252 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) qq250
     have qq254 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
     have qq255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq254
     have qq256 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq255
     have qq257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq256
     have qq258 := HeckeWeil.Money.payRight _ _ _ qq236 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq257)
     have qq261 := HeckeWeil.Money.payLeaf 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000 4404019200000000000000000000000000000000000000000000000000000000000000000000000000000000000000196619112996139008
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq262 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq261
     have qq263 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq262
     have qq264 := HeckeWeil.Money.payLeft _ _ _ qq235 _ (HeckeWeil.Money.payLeft _ _ _ qq226 _ qq263)
     have qq265 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 21 qq252 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393376376422399999999999999999999999999999999999999999999999999999999999999999999999999999999999994291188642340139008
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq226 + qq235 + qq251) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq251 _ qq264)
     have qq266 := HeckeWeil.Money.payLeaf 9363799142989824 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log 1)
     have qq267 := HeckeWeil.Money.payLeft _ _ _ qq198 _ (HeckeWeil.Money.payLeft _ _ _ qq155 _ qq266)
     have qq268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393376376422399999999999999999999999999999999999999999999999999999999999999999999999999999999999994291188642340139008
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq267
     have qq269 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq235 _ qq268)
     have qq271 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))
     have qq272 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq271
     have qq273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq272
     have qq274 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq273
     let qq275 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393376376422399999999999999999999999999999999999999999999999999999999999999999999999999999999999994291188642340139008
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000018726614047567872 (Real.log 1) + qq155 + qq198) + qq235
     have qq276 := HeckeWeil.Money.payRight _ _ _ qq275 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq274)
     have qq277 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 1 (qq275 + qq238)
       (qq275 + (qq237 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
       (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) qq276
     have qq278 := HeckeWeil.Money.payLeaf 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq279 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq278
     have qq280 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq279
     have qq281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq280
     have qq282 := HeckeWeil.Money.payRight _ _ _ qq275 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq281)
     have qq284 := HeckeWeil.Money.payLeaf 1048576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046814074522890240 629145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000028088444713734144
       (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq284
     have qq286 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq285
     have qq287 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq286
     have qq288 := HeckeWeil.Money.payRight _ _ _ qq275 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq287)
     have qq289 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 3
       (qq275 + (qq237 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 1048576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046814074522890240 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
       (qq275 + (qq237 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 1677721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000074902519236624384 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
       (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) qq288
     have qq290 := HeckeWeil.Money.payLeaf 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq291 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq290
     have qq292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 1677721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000074902519236624384 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq291
     have qq293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq292
     have qq294 := HeckeWeil.Money.payRight _ _ _ qq275 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq293)
     have qq297 := HeckeWeil.Money.payLeaf 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
       (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq297
     have qq299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419435013734399999999999999999999999999999999999999999999999999999999999999999999999999999999999998218777506062737408 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq298
     have qq300 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq299
     have qq301 := HeckeWeil.Money.payRight _ _ _ qq275 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq300)
     have qq302 := HeckeWeil.Money.payLeaf 419435013734399999999999999999999999999999999999999999999999999999999999999999999999999999999999998218777506062737408 4194304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187256298091560960
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq302
     have qq304 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq303
     have qq305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq304
     have qq306 := HeckeWeil.Money.payRight _ _ _ qq275 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq305)
     let qq307 := qq237 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419439208038399999999999999999999999999999999999999999999999999999999999999999999999999999999999998406033804154298368 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq308 := HeckeWeil.Money.payScale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 5
       (qq275 + (qq237 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419435013734399999999999999999999999999999999999999999999999999999999999999999999999999999999999998218777506062737408 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
       (qq275 + qq307) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq306
     have qq309 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000018726614047567872 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
       (Real.log 1)
     have qq310 := HeckeWeil.Money.payLeft _ _ _ qq198 _ (HeckeWeil.Money.payLeft _ _ _ qq155 _ qq309)
     have qq311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393376376422399999999999999999999999999999999999999999999999999999999999999999999999999999999999994291188642340139008
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq310
     have qq312 := HeckeWeil.Money.payLeft _ _ _ qq307 _ (HeckeWeil.Money.payLeft _ _ _ qq235 _ qq311)
     have qq314 := HeckeWeil.Money.payLeaf 0 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1048576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056177873665880064 (Real.log 1) + qq155) _
       (HeckeWeil.Money.payRight _ _ _ qq197 _ qq314)
     have qq316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393376376422399999999999999999999999999999999999999999999999999999999999999999999999999999999999994291188642340139008
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq315
     have qq317 := HeckeWeil.Money.payLeft _ _ _ qq307 _ (HeckeWeil.Money.payLeft _ _ _ qq235 _ qq316)
     have qq318 := HeckeWeil.Money.payLeaf 419439208038399999999999999999999999999999999999999999999999999999999999999999999999999999999999998406033804154298368 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998012795578162020352
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq319 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq318
     have qq320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq319
     have qq321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq320
     let qq322 := qq197 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq323 := HeckeWeil.Money.scale 1048576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056177873665880064 (Real.log 1) + qq155 + qq322
     let qq324 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393376376422399999999999999999999999999999999999999999999999999999999999999999999999999999999999994291188642340139008
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq323 + qq235
     have qq325 := HeckeWeil.Money.payRight _ _ _ qq324 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq321)
     let qq326 := qq237 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 838869608038399999999999999999999999999999999999999999999999999999999999999999999999999999999999996418829382316318720 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq327 := qq324 + qq326
     have qq328 := HeckeWeil.Money.payScale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 2 (qq324 + qq307) qq327 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq325
     have qq329 := HeckeWeil.Money.payLeaf 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 838869608038399999999999999999999999999999999999999999999999999999999999999999999999999999999999996418829382316318720 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq329
     have qq331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq330
     have qq332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq331
     have qq333 := HeckeWeil.Money.payRight _ _ _ qq324 _ (HeckeWeil.Money.payRight _ _ _ qq237 _ qq332)
     have qq335 := HeckeWeil.Money.payLeaf 1393376376422399999999999999999999999999999999999999999999999999999999999999999999999999999999999994291188642340139008 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998012795578162020352
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq335
     have qq337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq336
     have qq338 := HeckeWeil.Money.payLeft _ _ _ qq235 _ (HeckeWeil.Money.payLeft _ _ _ qq323 _ qq337)
     have qq339 := HeckeWeil.Money.payScale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 2 qq327 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq323 + qq235 + qq326) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq326 _ qq338)
     have qq340 := HeckeWeil.Money.payLeaf 1048576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056177873665880064 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176
       (Real.log 1)
     have qq341 := HeckeWeil.Money.payLeft _ _ _ qq322 _ (HeckeWeil.Money.payLeft _ _ _ qq155 _ qq340)
     have qq342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq341
     have qq343 := HeckeWeil.Money.payLeft _ _ _ qq326 _ (HeckeWeil.Money.payLeft _ _ _ qq235 _ qq342)
     let qq345 := HeckeWeil.Money.scale 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999062575662746890240 (Real.log 1) + qq155
     let qq346 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq345 + qq322)
     have qq347 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq96
     have qq348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq95 + HeckeWeil.Money.scale 0 qq88) _ qq347
     have qq349 := HeckeWeil.Money.payRight _ _ _ qq346 _ (HeckeWeil.Money.payLeft _ _ _ qq234 _ qq348)
     have qq350 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq88
     have qq351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq95) _ qq350
     have qq352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 qq96) _ qq351
     have qq353 := HeckeWeil.Money.payRight _ _ _ qq346 _ (HeckeWeil.Money.payLeft _ _ _ qq234 _ qq352)
     have qq354 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq326 _ qq349) (HeckeWeil.Money.payLeft _ _ _ qq326 _ qq353)
     have qq355 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq95
     have qq356 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq88) _ qq355
     have qq357 := HeckeWeil.Money.payLeft _ _ _ qq234 _ (HeckeWeil.Money.payRight _ _ _ qq160 _ qq356)
     have qq358 := HeckeWeil.Money.payLeft _ _ _ qq326 _ (HeckeWeil.Money.payRight _ _ _ qq346 _ qq357)
     have qq363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 _ qq322 qq345 qq92
       (@HeckeWeil.Money.payLeft 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 _ qq197 _ qq92
       (@HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 qq92)))
     let qq364 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 qq95
     let qq365 := qq160 + (qq364 + HeckeWeil.Money.scale 0 qq88)
     let qq366 := qq365 + qq234
     have qq367 := HeckeWeil.Money.payLeft _ _ _ qq326 _ (HeckeWeil.Money.payLeft _ _ _ qq366 _ qq363)
     have qq368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 qq92) _ qq314
     have qq369 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq345 _ qq368)
     have qq370 := HeckeWeil.Money.payLeft _ _ _ qq326 _ (HeckeWeil.Money.payLeft _ _ _ qq366 _ qq369)
     have qq371 := HeckeWeil.Money.payLeaf 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 qq77
     have qq372 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999062575662746890240 (Real.log 1)) _ qq371
     have qq373 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 qq92 + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176
       (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq372
     have qq374 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq373
     have qq375 := HeckeWeil.Money.payLeft _ _ _ qq326 _ (HeckeWeil.Money.payLeft _ _ _ qq366 _ qq374)
     have qq380 := fun (qq376 : 0 < qq57) => have qq379 := (fun (qq377 : qq51 ≤ 0) => have qq378 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame qq51 1) qq377 :); (HeckeWeil.Money.absurdLe _ _ qq378 qq376 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq379 :)
     have qq386 := fun (qq381 : 0 < qq63) (qq382 : 0 ≤ qq4) => have qq385 := (fun (qq383 : qq57 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq383 qq382) qq381 :); (HeckeWeil.Money.refuteLe _ _ qq385 :)
     have qq390 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18727598285979648 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (@HeckeWeil.Money.payRight 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 _ qq174 qq173 qq81
       (@HeckeWeil.Money.payLeaf 0 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 qq81))
     have qq391 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 838869608038399999999999999999999999999999999999999999999999999999999999999999999999999999999999996418829382316318720 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payRight _ _ _ qq172 _ qq390)
     let qq392 := HeckeWeil.Money.scale 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999062575662746890240
       (Real.log 1) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998022159377305010176 qq77
     let qq393 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq392 + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 qq92 + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176
       (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + qq366
     let qq394 := HeckeWeil.Money.scale 0 qq81
     let qq395 := qq173 + qq394
     let qq396 := qq395 + (HeckeWeil.Money.scale 18727598285979648 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let qq397 := qq172 + qq396 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 838869608038399999999999999999999999999999999999999999999999999999999999999999999999999999999999996418829382316318720 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq398 := qq393 + qq397
     have qq399 := HeckeWeil.Money.payScale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224 1000000 qq398 (qq393 + qq326) qq81 (HeckeWeil.Money.payRight _ _ _ qq393 _ qq391)
     have qq400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 209715409715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999015760603985588224 _ qq180 qq392 qq92
       (@HeckeWeil.Money.payLeft 209715409715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999015760603985588224 _ _ _ qq92
       (@HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 209715409715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999015760603985588224 qq92)))
     have qq401 := HeckeWeil.Money.payLeft _ _ _ qq397 _ (HeckeWeil.Money.payLeft _ _ _ qq366 _ qq400)
     let qq402 := qq392 + qq180
     let qq403 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812806776422399999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq402
     have qq404 := HeckeWeil.Money.payScale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224 1000001 qq398 (qq403 + qq366 + qq397) qq92 qq401
     have qq409 := fun (qq405 : 0 ≤ qq57) => have qq408 := (fun (qq406 : qq51 < 0) => have qq407 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.oddSame qq51 1) qq406 :); (HeckeWeil.Money.absurdLt _ _ qq407 qq405 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq408 :)
     have qq413 := HeckeWeil.Money.payRight _ _ _ qq365 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ qq194 qq233 qq86
       (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ qq164 qq193 qq86
       (@HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq86)))
     have qq414 := HeckeWeil.Money.payLeft _ _ _ qq397 _ (HeckeWeil.Money.payRight _ _ _ qq403 _ qq413)
     let qq415 := HeckeWeil.Money.scale 0 qq86
     have qq416 := HeckeWeil.Money.payLeft _ _ _ (qq193 + qq415 + qq233) _ (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ qq160 qq88
       (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ qq161 qq364 qq88 qq350))
     have qq417 := HeckeWeil.Money.payLeft _ _ _ qq397 _ (HeckeWeil.Money.payRight _ _ _ qq403 _ qq416)
     let qq418 := qq160 + (qq364 + qq161)
     have qq419 := HeckeWeil.Money.payRight _ _ _ qq418 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ qq233 qq89
       (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq193 _ qq415 qq89
       (@HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq89)))
     have qq420 := HeckeWeil.Money.payLeft _ _ _ qq397 _ (HeckeWeil.Money.payRight _ _ _ qq403 _ qq419)
     have qq425 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq85
     have qq426 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))) _ qq425
     have qq427 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq89 + qq415) _ qq426
     have qq428 := HeckeWeil.Money.payRight _ _ _ qq403 _ (HeckeWeil.Money.payRight _ _ _ qq418 _ qq427)
     have qq429 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))
     let qq430 := HeckeWeil.Money.scale 0 qq85
     have qq431 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq89 + qq415) _
       (HeckeWeil.Money.payRight _ _ _ qq430 _ qq429)
     have qq432 := HeckeWeil.Money.payRight _ _ _ qq403 _ (HeckeWeil.Money.payRight _ _ _ qq418 _ qq431)
     have qq433 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq86
     have qq434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq89) _ qq433
     have qq435 := HeckeWeil.Money.payLeft _ _ _ (qq430 + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))) _ qq434
     have qq436 := HeckeWeil.Money.payRight _ _ _ qq403 _ (HeckeWeil.Money.payRight _ _ _ qq418 _ qq435)
     have qq437 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq397 _ qq432) (HeckeWeil.Money.payLeft _ _ _ qq397 _ qq436)
     have qq438 := HeckeWeil.Money.DB.scaleSame 2999999999999999999999 0 qq83
     have qq441 := HeckeWeil.Money.payLeaf 0 9363799142989824 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9363799142989824 qq169 + HeckeWeil.Money.scale 0 qq124) _ qq441
     have qq443 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 838869608038399999999999999999999999999999999999999999999999999999999999999999999999999999999999996418829382316318720 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payLeft _ _ _ qq396 _ qq442)
     let qq444 := qq165 + (qq430 + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)))
     let qq445 := qq418 + qq444
     let qq446 := qq403 + qq445
     have qq447 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 qq169) _ (HeckeWeil.Money.payLeaf 0 9363799142989824 qq124)
     have qq448 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq447
     have qq449 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 838869608038399999999999999999999999999999999999999999999999999999999999999999999999999999999999996418829382316318720 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payLeft _ _ _ qq396 _ qq448)
     have qq450 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq446 _ qq443) (HeckeWeil.Money.payRight _ _ _ qq446 _ qq449)
     have qq451 := HeckeWeil.Money.payLeaf 9363799142989824 9363799142989824 qq169
     have qq452 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq124) _ qq451
     have qq453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq452
     have qq454 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 838869608038399999999999999999999999999999999999999999999999999999999999999999999999999999999999996418829382316318720 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payLeft _ _ _ qq396 _ qq453)
     have qq457 := HeckeWeil.Money.payLeaf 1677726004019199999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360 135080772403200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq457
     have qq459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq458
     have qq460 := HeckeWeil.Money.payLeft _ _ _ qq445 _ (HeckeWeil.Money.payLeft _ _ _ qq402 _ qq459)
     let qq461 := HeckeWeil.Money.scale 18727598285979648 qq169
     let qq462 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq461 + HeckeWeil.Money.scale 0 qq124)
     let qq463 := qq462 + qq396
     let qq464 := qq463 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 838869608038399999999999999999999999999999999999999999999999999999999999999999999999999999999999996418829382316318720 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq465 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1677726004019199999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq402 + qq445 + qq464
     have qq466 := HeckeWeil.Money.payScale 13508077240320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 qq465 (qq446 + qq464) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq464 _ qq460)
     have qq467 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1677726004019199999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq203
     have qq468 := HeckeWeil.Money.payLeft _ _ _ qq445 _ (HeckeWeil.Money.payLeft _ _ _ qq402 _ qq467)
     let qq469 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1677726004019199999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq402 + qq445
     let qq470 := qq469 + qq464
     have qq471 := HeckeWeil.Money.payScale 13508077240320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 qq465 qq470 1 (HeckeWeil.Money.payLeft _ _ _ qq464 _ qq468)
     have qq473 := HeckeWeil.Money.payLeaf 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq474 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq473
     have qq475 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq474
     have qq476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq475
     have qq477 := HeckeWeil.Money.payRight _ _ _ qq469 _ (HeckeWeil.Money.payRight _ _ _ qq463 _ qq476)
     let qq478 := qq463 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq479 := qq469 + qq478
     have qq480 := HeckeWeil.Money.payScale 102401075199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999562845383583535 4096 qq479 qq470 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq477
     have qq481 := HeckeWeil.Money.payLeaf 1677726004019199999999999999999999999999999999999999999999999999999999999999999999999999999999999992303984220502159360 973936626227199999999999999999999999999999999999999999999999999999999999999999999999999999999999995842222443263001385
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq482 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq481
     have qq483 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ qq482
     have qq484 := HeckeWeil.Money.payLeft _ _ _ qq445 _ (HeckeWeil.Money.payLeft _ _ _ qq402 _ qq483)
     let qq485 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2651662630246399999999999999999999999999999999999999999999999999999999999999999999999999999999999988146206663765160745
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq402 + qq445
     let qq486 := qq485 + qq478
     have qq487 := HeckeWeil.Money.payScale 102401075199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999562845383583535 9511 qq479 qq486 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq478 _ qq484)
     have qq490 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ qq396 qq462 _
       (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ qq395 _ qq230))
     let qq491 := qq462 + (qq395 + (HeckeWeil.Money.scale 18727598285979648 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq492 := qq485 + qq491
     have qq493 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 4096 qq492 qq486 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
       (HeckeWeil.Money.payRight _ _ _ qq485 _ qq490)
     have qq494 := HeckeWeil.Money.payLeaf 2651662630246399999999999999999999999999999999999999999999999999999999999999999999999999999999999988146206663765160745 332441600000000000000000000000000000000000000000000000000000000000000000000000000000000000000014841981732281559
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq495 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq494
     have qq496 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ qq495
     have qq497 := HeckeWeil.Money.payLeft _ _ _ qq445 _ (HeckeWeil.Money.payLeft _ _ _ qq402 _ qq496)
     let qq498 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2651662962687999999999999999999999999999999999999999999999999999999999999999999999999999999999999988161048645497442304
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq402 + qq445
     have qq499 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 6493 qq492 (qq498 + qq491) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq491 _ qq497)
     have qq501 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payRight 9363799142989824 _ _ qq462 _ (@HeckeWeil.Money.payRight 9363799142989824 _ _ qq395 _ qq217))
     have qq502 := HeckeWeil.Money.payRight _ _ _ qq461 _ (HeckeWeil.Money.payLeaf 0 9363799142989824 qq124)
     have qq503 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq502
     have qq504 := HeckeWeil.Money.payLeft _ _ _ (qq395 + (HeckeWeil.Money.scale 9363799142989824 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ qq503
     have qq505 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq504
     let qq507 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq461 + qq170)
     have qq508 := HeckeWeil.Money.payLeaf 0 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 qq79
     have qq509 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9363799142989824 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq508)
     have qq510 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payRight _ _ _ qq507 _ qq509)
     have qq511 := HeckeWeil.Money.payLeaf 0 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 qq81
     let qq512 := HeckeWeil.Money.scale 0 qq79
     have qq513 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9363799142989824 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payRight _ _ _ qq512 _ qq511)
     have qq514 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payRight _ _ _ qq507 _ qq513)
     have qq519 := fun (qq515 : 0 < qq51) => have qq518 := (fun (qq516 : qq7 ≤ 0) => have qq517 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq7) qq516 :); (HeckeWeil.Money.absurdLe _ _ qq517 qq515 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq518 :)
     let qq523 := HeckeWeil.Money.scale 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999062575662746890240
       (Real.log 1) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 qq77 + qq180
     have qq524 := HeckeWeil.Money.payLeaf 1393371762687999999999999999999999999999999999999999999999999999999999999999999999999999999999999994066479116153442304 1258291199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999994094569529344000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq525 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq524
     have qq526 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ qq525
     have qq527 := HeckeWeil.Money.payLeft _ _ _ qq445 _ (HeckeWeil.Money.payLeft _ _ _ qq523 _ qq526)
     let qq528 := qq507 + (qq512 + qq174 + (HeckeWeil.Money.scale 9363799142989824 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq529 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371762687999999999999999999999999999999999999999999999999999999999999999999999999999999999999994066479116153442304
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq523 + qq445
     have qq530 := HeckeWeil.Money.payScale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 6 (qq529 + qq528)
       (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2651662962687999999999999999999999999999999999999999999999999999999999999999999999999999999999999988161048645497442304
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq523 + qq445 + qq528) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq528 _ qq527)
     have qq531 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2651662962687999999999999999999999999999999999999999999999999999999999999999999999999999999999999988161048645497442304
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 _ qq392 qq180 qq77
       (@HeckeWeil.Money.payRight 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 _ _ _ qq77
       (@HeckeWeil.Money.payLeaf 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 qq77)))
     have qq532 := HeckeWeil.Money.payLeft _ _ _ qq528 _ (HeckeWeil.Money.payLeft _ _ _ qq445 _ qq531)
     have qq533 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payRight 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 _ qq176 qq507 qq79
       (@HeckeWeil.Money.payLeft 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 _ qq175 _ qq79
       (@HeckeWeil.Money.payLeft 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999015761588224000000 qq512 qq173 qq174 qq79 qq508)))
     have qq536 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payLeft 9363799142989824 _ qq507 qq176 qq169 (@HeckeWeil.Money.payRight 9363799142989824 qq171 _ _ qq169 (@HeckeWeil.Money.payLeft 9363799142989824 _ qq461 qq170 qq169 qq451)))
     have qq537 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371762687999999999999999999999999999999999999999999999999999999999999999999999999999999999999994066479116153442304
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 9363799142989824 _ qq345 qq180 qq77 (@HeckeWeil.Money.payRight 9363799142989824 _ qq155 _ qq77
       (@HeckeWeil.Money.payLeaf 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 9363799142989824 qq77)))
     let qq538 := HeckeWeil.Money.scale 0 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + qq171 + qq176 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq539 := HeckeWeil.Money.payLeft _ _ _ qq538 _ (HeckeWeil.Money.payLeft _ _ _ qq445 _ qq537)
     have qq541 := HeckeWeil.Money.payLeft _ _ _ qq444 _ (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq162 _ qq160 qq95
       (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ qq364 qq161 qq95 qq355))
     let qq542 := qq345 + qq180
     let qq543 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371762687999999999999999999999999999999999999999999999999999999999999999999999999999999999999994066479116153442304
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq542
     have qq544 := HeckeWeil.Money.payLeft _ _ _ qq538 _ (HeckeWeil.Money.payRight _ _ _ qq543 _ qq541)
     have qq545 := HeckeWeil.Money.payLeaf 1393371762687999999999999999999999999999999999999999999999999999999999999999999999999999999999999994066479116153442304 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq545
     have qq547 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ qq546
     let qq548 := qq163 + qq444
     have qq549 := HeckeWeil.Money.payLeft _ _ _ qq548 _ (HeckeWeil.Money.payLeft _ _ _ qq542 _ qq547)
     let qq550 := HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994075841931058020352
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq542
     have qq551 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 1 (qq543 + qq548 + qq538) (qq550 + qq548 + qq538) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq538 _ qq549)
     have qq552 := HeckeWeil.Money.payRight _ _ _ qq550 _ (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq444 _ qq163 qq85
       (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ qq167 qq165 qq85
       (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq430 qq166 _ qq85 qq425)))
     have qq553 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq551 (HeckeWeil.Money.payLeft _ _ _ qq538 _ qq552)
     have qq556 := HeckeWeil.Money.payLeaf 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999053211863603900416 9363799142989824 (Real.log 1)
     have qq557 := HeckeWeil.Money.payLeft _ _ _ qq180 _ (HeckeWeil.Money.payLeft _ _ _ qq155 _ qq556)
     have qq558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994075841931058020352
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq557
     have qq559 := HeckeWeil.Money.payLeft _ _ _ qq538 _ (HeckeWeil.Money.payLeft _ _ _ qq168 _ qq558)
     have qq560 := HeckeWeil.Money.payLeaf 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994075841931058020352 18727598285979648 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq561 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9363799142989824 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq560
     have qq562 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ qq561
     have qq563 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payLeft _ _ _ qq181 _ qq562)
     have qq564 := HeckeWeil.Money.payScale 9363799142989824 2
       (HeckeWeil.Money.scale 93637991429898240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 9363799142989824
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393371972403199999999999999999999999999999999999999999999999999999999999999999999999999999999999994075841931058020352
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq181 + qq168 + qq538) (qq182 + qq538) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq538 _ qq563)
     have qq565 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 419434804019199999999999999999999999999999999999999999999999999999999999999999999999999999999999998209414691158159360 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 209715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999006397789081010176 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payLeft 9363799142989824 _ qq172 qq176 _ (@HeckeWeil.Money.payLeft 9363799142989824 _ _ qq171 _ qq441))
     have qq566 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq564 (HeckeWeil.Money.payRight _ _ _ qq182 _ qq565)
     have qq567 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq575 := fun (qq69 : qq70 = qq71 → qq28 = qq29 → 0 < qq51 → qq7 ≤ qq28 → 0 < qq29) (qq72 : qq70 = qq71 → qq73 = qq71 → qq73 ≤ qq74 → 0 < qq51 → HeckeWeil.Money.scale 32 qq7 ≤ qq74)
       (qq75 : qq70 = qq71 → qq73 = qq71 → qq73 ≤ qq74 → 0 < qq51 → HeckeWeil.Money.scale 64 qq7 < qq74)
       (qq76 : qq78 < qq79 → qq79 ≤ qq81 → qq85 = qq87 → qq86 = qq90 → qq91 = qq93 → qq92 = qq94 → 0 < qq51 → qq95 = qq97 → 0 < qq63 → qq101 = qq103 → qq102 = qq106 → qq105 = qq108 → qq73 ≤ qq74 → HeckeWeil.Money.scale 6492 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0) → Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0) → Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 5 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0) → Real.log 1 = 0 → qq63 < qq109 → qq73 = qq71 → qq109 = qq109 → qq107 = HeckeWeil.Money.scale 2000 qq74 → qq104 = -qq110 → qq110 = HeckeWeil.Money.scale 4000 qq74 → qq89 = qq111 → qq96 = qq112 → qq70 = qq71 → qq95 < qq113)
       (qq114 : qq96 = qq112 → qq89 = qq111 → Real.log 1 = 0 → Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) → Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0) → Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3124 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → qq95 = qq97 → qq92 = qq94 → qq91 = qq93 → qq86 = qq90 → qq85 = qq87 → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → qq79 ≤ qq81 → qq78 < qq79 → qq95 < qq113 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → 1 ≤ HeckeWeil.Money.scale 4 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq115 : qq29 ≤ qq7) (qq116 : qq101 = qq103) (qq117 : qq102 = qq106) (qq118 : qq105 = qq108) (qq119 : qq73 ≤ qq74) (qq120 : qq7 ≤ qq28) (qq121 : qq28 = qq29) (qq122 : 0 ≤ qq4) (qq123 : Real.log
       (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq124) (qq125 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq126 : HeckeWeil.Money.scale 6492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0))) (qq127 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq128 : Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq129 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (qq130 : Real.log (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1)
       (qq131 : Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (qq132 : Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) (qq133 : Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq134 : Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 1
       (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) (qq135 : Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) (qq136 : Real.log (HeckeWeil.Money.NormLemma.qp 5 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (qq137 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (qq138 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq139 : Real.log 1 = 0) (qq140 : qq74 ≤ qq80) (qq141 : 0 < qq4) (qq142 : qq63 < qq109) (qq143 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq144 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq145 : qq73 = qq71) (qq146 : qq109 = qq109) (qq147 : qq107 = HeckeWeil.Money.scale 2000 qq74) (qq148 : qq104 = -qq110) (qq149 : qq110 = HeckeWeil.Money.scale 4000 qq74) (qq150 : qq89 = qq111) (qq151 : qq96 = qq112)
       (qq152 : qq70 = qq71) (qq153 : @LT.lt ℝ _ 0 1) => have qq186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq183 qq185 (HeckeWeil.Money.flipEq _ _ qq151) :); have qq202 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq189 qq201
       (HeckeWeil.Money.weakenEq _ _ qq150) :); have qq214 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq208 qq213 (@HeckeWeil.Money.flipEq _ _ qq144) :); have qq215 := (HeckeWeil.Money.stepLL _ _ _ qq186
       (HeckeWeil.Money.stepLL _ _ _ qq202 qq214) :); have qq220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq177 _ qq212) (HeckeWeil.Money.payRight _ _ _ qq206 _ qq219) (@HeckeWeil.Money.flipEq _ _ qq143) :);
       have qq224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq223 (@HeckeWeil.Money.payZero 209716248575999999999999999999999999999999999999999999999999999999999999999999999999999999999999999043848064460910592 _)
       (HeckeWeil.Money.weakenEq _ _ qq139) :); have qq245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq228 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq240 qq244) (@HeckeWeil.Money.weakenEq _ _ qq135) :);
       have qq259 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq244 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq253 qq258) (@HeckeWeil.Money.weakenEq _ _ qq134) :); have qq260 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq220 qq224)
       (HeckeWeil.Money.stepLL _ _ _ qq245 qq259) :); have qq270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq258 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq265 qq269) (@HeckeWeil.Money.weakenEq _ _ qq133) :);
       have qq283 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 qq238 qq251 _ _
       (HeckeWeil.Money.payRight _ _ _ qq237 _ qq249)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq277 qq282) (@HeckeWeil.Money.weakenEq _ _ qq132) :); have qq295 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ qq275 _
       (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ qq237 _
       (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ _ _ qq273))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq289 qq294)
       (@HeckeWeil.Money.weakenEq _ _ qq131) :); have qq296 := (HeckeWeil.Money.stepLL _ _ _ qq270 (HeckeWeil.Money.stepLL _ _ _ qq283 qq295) :); have qq313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq301
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq308 qq312) (@HeckeWeil.Money.weakenEq _ _ qq130) :); have qq334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq317 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq328 qq333)
       (@HeckeWeil.Money.weakenEq _ _ qq129) :); have qq344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq333 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq339 qq343) (@HeckeWeil.Money.weakenEq _ _ qq128) :);
       have qq472 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq466 qq471 qq137 :); have qq488 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq480 qq487 qq127 :); have qq500 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq493 qq499 qq125 :);
       have qq506 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq498 _ qq501) (HeckeWeil.Money.payRight _ _ _ qq498 _ qq505) qq123 :); have qq574 := (fun (qq154 : 0 < qq63) =>
       have qq359 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq154) :); have qq360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq354 qq358 qq359 :); have qq361 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq313 qq334) (HeckeWeil.Money.stepLL _ _ _ qq344 qq360) :); have qq362 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq215 qq260) (HeckeWeil.Money.stepLL _ _ _ qq296 qq361) :);
       have qq387 := (HeckeWeil.Money.protectCut _ qq380 (HeckeWeil.Money.protectCut _ qq386 qq154 qq122) :); have qq388 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq387) :);
       have qq389 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq367 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq370 qq375) qq388 :); have qq410 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq386 qq154 qq122) :);
       have qq411 := (HeckeWeil.Money.DB.rpQ _ 1000000 999999 (HeckeWeil.Money.protectCut _ qq409 qq410) :); have qq412 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq399 qq404 (HeckeWeil.Money.weakenEq _ _ qq411) :);
       have qq421 := (HeckeWeil.Money.DB.mulPP _ _ qq141 (HeckeWeil.Money.DB.evenPos _ 2 qq387) :); have qq422 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq421) :);
       have qq423 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq414 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq417 qq420) qq422 :); have qq424 := (HeckeWeil.Money.stepLL _ _ _ qq389 (HeckeWeil.Money.stepLL _ _ _ qq412 qq423) :);
       have qq439 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos qq438 qq421) :); have qq440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq397 _ qq428) qq437 (HeckeWeil.Money.weakenEq _ _ qq439) :);
       have qq455 := (HeckeWeil.Money.DB.mulLogP _ _ (qq69 qq152 qq121 qq387 qq120) :); have qq456 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq450 (HeckeWeil.Money.payRight _ _ _ qq446 _ qq454) (HeckeWeil.Money.flipEq _ _ qq455) :);
       have qq489 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq440 qq456) (HeckeWeil.Money.stepTL _ _ _ qq472 qq488) :); have qq520 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 qq7) _
       (@HeckeWeil.Money.Bridge.dyadic _ qq7 qq77 (HeckeWeil.Money.Bridge.right qq7) 5) _ _ _ (HeckeWeil.Money.Bridge.right qq74) (HeckeWeil.Money.protectCut _ qq519 qq387) (qq72 qq152 qq145 qq119 qq387) :);
       have qq521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq498 _ qq510) (HeckeWeil.Money.payRight _ _ _ qq498 _ qq514) (HeckeWeil.Money.DB.logPosLe _ _ qq520 qq140) :);
       have qq522 := (HeckeWeil.Money.stepLL _ _ _ qq500 (HeckeWeil.Money.stepLL _ _ _ qq506 qq521) :); have qq534 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 qq7) _ (@HeckeWeil.Money.Bridge.dyadic _ qq7 qq77
       (HeckeWeil.Money.Bridge.right qq7) 6) _ _ _ (HeckeWeil.Money.Bridge.right qq74) (HeckeWeil.Money.protectCut _ qq519 qq387) (qq75 qq152 qq145 qq119 qq387) :); have qq535 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq530 qq532) (HeckeWeil.Money.payRight _ _ _ qq529 _ qq533) qq534 :); have qq540 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq529 _ qq536) qq539
       (@HeckeWeil.Money.Bridge.cmpLe _ qq29 qq169 (@HeckeWeil.Money.Bridge.right qq29) _ qq7 qq77 (HeckeWeil.Money.Bridge.right qq7) (qq69 qq152 qq121 qq387 qq120) qq115) :); have qq554 := (qq76 qq534
       (HeckeWeil.Money.DB.logPosLe _ _ qq520 qq140) qq439 (HeckeWeil.Money.DB.mulLogP _ _ qq421) qq411 (HeckeWeil.Money.DB.mulLogP _ _ qq387) qq387
       (HeckeWeil.Money.DB.mulLogP _ _ qq154) qq154 qq116 qq117 qq118 qq119 qq126 qq127 qq128 qq129 qq130 qq131 qq132 qq133 qq134 qq135 qq136 qq139 qq142 qq145 qq146 qq147 qq148 qq149 qq150 qq151 qq152 :);
       have qq555 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq544 qq553 qq554 :); have qq568 := (qq114 qq151 qq150 qq139 qq135 qq134 qq133 qq132 qq131 qq130 qq129 qq128 (HeckeWeil.Money.DB.mulLogP _ _ qq154)
       (HeckeWeil.Money.DB.mulLogP _ _ qq387) qq411 (HeckeWeil.Money.DB.mulLogP _ _ qq421) qq439 qq127 qq125 (HeckeWeil.Money.DB.logPosLe _ _ qq520 qq140) qq534 qq554 qq138 :); have qq569 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
       (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq567 2) qq153 qq568 :);
       have qq570 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq559 qq566 qq569 :); have qq571 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq535 qq540) (HeckeWeil.Money.stepTL _ _ _ qq555 qq570) :);
       have qq572 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq424 qq489) (HeckeWeil.Money.stepLT _ _ _ qq522 qq571) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq362 qq572) :) :);
       (HeckeWeil.Money.refuteLt _ _ qq574 :)
     let qq581 := HeckeWeil.Money.scale 0 qq51
     let qq582 := HeckeWeil.Money.scale 100 qq29 + HeckeWeil.Money.scale 100 qq28
     let qq583 := qq71 + qq581 + qq582
     have qq584 := HeckeWeil.Money.payScale 1 1 qq583 (qq71 + qq70 + qq582) qq51 (@HeckeWeil.Money.payLeft 1 _ _ _ qq51 (@HeckeWeil.Money.payRight 1 _ qq70 qq71 qq51 (@HeckeWeil.Money.payLeaf 0 1 qq51)))
     have qq585 := HeckeWeil.Money.payScale 1 100 qq583 (HeckeWeil.Money.scale 200 qq7 + qq581 + qq582) qq7 (@HeckeWeil.Money.payLeft 100 _ _ qq582 qq7 (@HeckeWeil.Money.payLeft 100 qq71 _ qq581 qq7 (@HeckeWeil.Money.payLeaf 100 100 qq7)))
     have qq587 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq29) _ (HeckeWeil.Money.payLeaf 0 100 qq28)
     have qq588 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq7 + qq581) _ qq587
     have qq589 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq28) _ (HeckeWeil.Money.payLeaf 100 100 qq29)
     have qq590 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq7 + qq581) _ qq589
     have qq592 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq7 + qq581 + (HeckeWeil.Money.scale 200 qq29 + HeckeWeil.Money.scale 0 qq28))
     have qq593 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq7) _ (HeckeWeil.Money.payLeaf 0 1 qq51)
     have qq594 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq29 + HeckeWeil.Money.scale 0 qq28) _ qq593
     have qq600 := fun (qq576 : qq70 = qq71) (qq577 : qq28 = qq29) (qq578 : 0 < qq51) (qq579 : qq7 ≤ qq28) => have qq586 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq584 qq585 (HeckeWeil.Money.weakenEq _ _ qq576) :);
       have qq591 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq588 qq590 (HeckeWeil.Money.weakenEq _ _ qq577) :); have qq595 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq592 qq594 qq578 :); have qq596 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 100 _ _ _ qq7 (@HeckeWeil.Money.payLeft 100 qq71 _ qq70 qq7 (@HeckeWeil.Money.payLeaf 100 100 qq7))) (@HeckeWeil.Money.payRight 100 _ qq582 _ qq28 qq587) qq579 :); have qq599 := (fun (qq580 : qq29 ≤ 0) =>
       have qq597 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq29 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq29 qq589) (@HeckeWeil.Money.payZero 100 _) qq580) qq596 :); have qq598 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq586 qq591) (HeckeWeil.Money.stepTL _ _ _ qq595 qq597) :); (HeckeWeil.Money.crash _ qq598 :) :); (HeckeWeil.Money.refuteLe _ _ qq599 :)
     let qq606 := HeckeWeil.Money.scale 2500 qq7
     let qq607 := HeckeWeil.Money.scale 25 qq74 + HeckeWeil.Money.scale 25 qq73
     let qq608 := qq606 + qq581 + qq607
     let qq609 := HeckeWeil.Money.scale 17 qq51
     let qq610 := qq606 + qq609 + qq607
     have qq611 := HeckeWeil.Money.payScale 17 1 qq608 qq610 qq51 (@HeckeWeil.Money.payLeft 17 _ _ _ qq51 (@HeckeWeil.Money.payRight 17 qq581 _ _ qq51 (@HeckeWeil.Money.payLeaf 0 17 qq51)))
     let qq612 := HeckeWeil.Money.scale 4200 qq7 + qq581 + qq607
     have qq613 := HeckeWeil.Money.payScale 17 100 qq608 qq612 qq7 (@HeckeWeil.Money.payLeft 1700 _ _ qq607 qq7 (@HeckeWeil.Money.payLeft 1700 qq606 _ qq581 qq7 (@HeckeWeil.Money.payLeaf 2500 1700 qq7)))
     have qq615 := HeckeWeil.Money.payScale 25 100 (HeckeWeil.Money.scale 1700 qq7 + qq581 + qq607) qq612 qq7 (@HeckeWeil.Money.payLeft 2500 _ _ qq607 qq7 (@HeckeWeil.Money.payLeft 2500 _ _ qq581 qq7
       (@HeckeWeil.Money.payLeaf 1700 2500 qq7)))
     have qq617 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25 qq74) _ (HeckeWeil.Money.payLeaf 25 25 qq73)
     have qq618 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 qq7 + qq581) _ qq617
     have qq619 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25 qq73) _ (HeckeWeil.Money.payLeaf 25 25 qq74)
     have qq620 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 qq7 + qq581) _ qq619
     have qq622 := HeckeWeil.Money.payZero 17 (HeckeWeil.Money.scale 1700 qq7 + qq581 + (HeckeWeil.Money.scale 50 qq74 + HeckeWeil.Money.scale 25 qq73))
     have qq623 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 qq7) _ (HeckeWeil.Money.payLeaf 0 17 qq51)
     have qq624 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 qq74 + HeckeWeil.Money.scale 25 qq73) _ qq623
     have qq626 := HeckeWeil.Money.payScale 25 32 (HeckeWeil.Money.scale 1700 qq7 + qq609 + qq607) qq610 qq7 (@HeckeWeil.Money.payLeft 800 _ _ qq607 qq7 (@HeckeWeil.Money.payLeft 800 _ qq606 qq609 qq7
       (@HeckeWeil.Money.payLeaf 1700 800 qq7)))
     have qq631 := fun (qq601 : qq70 = qq71) (qq602 : qq73 = qq71) (qq603 : qq73 ≤ qq74) (qq604 : 0 < qq51) => have qq614 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq611 qq613 (HeckeWeil.Money.weakenEq _ _ qq601) :);
       have qq616 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq615 (@HeckeWeil.Money.payRight 25 qq607 _ _ qq73 (@HeckeWeil.Money.payRight 25 _ _ _ qq73 (@HeckeWeil.Money.payLeaf 25 25 qq73))) (HeckeWeil.Money.flipEq _ _ qq602) :);
       have qq621 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq618 qq620 qq603 :); have qq625 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq622 qq624 qq604 :); have qq630 := (fun (qq605 : qq74 < HeckeWeil.Money.scale 32 qq7) =>
       have qq627 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 qq607 _ _ qq74 qq619) qq626 qq605 :); have qq628 := (HeckeWeil.Money.stepLT _ _ _ qq621 (HeckeWeil.Money.stepTT _ _ _ qq625 qq627) :);
       have qq629 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq614 qq616) qq628 :); (HeckeWeil.Money.crash _ qq629 :) :); (HeckeWeil.Money.refuteLt _ _ qq630 :)
     let qq637 := HeckeWeil.Money.scale 9 qq51
     let qq638 := qq606 + qq637 + qq607
     have qq639 := HeckeWeil.Money.payScale 9 1 qq608 qq638 qq51 (@HeckeWeil.Money.payLeft 9 _ _ qq607 qq51 (@HeckeWeil.Money.payRight 9 qq581 _ qq606 qq51 (@HeckeWeil.Money.payLeaf 0 9 qq51)))
     let qq640 := HeckeWeil.Money.scale 3400 qq7 + qq581 + qq607
     have qq641 := HeckeWeil.Money.payScale 9 100 qq608 qq640 qq7 (@HeckeWeil.Money.payLeft 900 _ _ qq607 qq7 (@HeckeWeil.Money.payLeft 900 qq606 _ qq581 qq7 (@HeckeWeil.Money.payLeaf 2500 900 qq7)))
     have qq643 := HeckeWeil.Money.payScale 25 100 (HeckeWeil.Money.scale 900 qq7 + qq581 + qq607) qq640 qq7 (@HeckeWeil.Money.payLeft 2500 _ _ qq607 qq7 (@HeckeWeil.Money.payLeft 2500 _ _ qq581 qq7 (@HeckeWeil.Money.payLeaf 900 2500 qq7)))
     have qq645 := HeckeWeil.Money.payZero 9 (HeckeWeil.Money.scale 900 qq7 + qq581 + (HeckeWeil.Money.scale 50 qq74 + HeckeWeil.Money.scale 25 qq73))
     have qq646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 900 qq7) _ (HeckeWeil.Money.payLeaf 0 9 qq51)
     have qq647 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 qq74 + HeckeWeil.Money.scale 25 qq73) _ qq646
     have qq649 := HeckeWeil.Money.payScale 25 64 (HeckeWeil.Money.scale 900 qq7 + qq637 + qq607) qq638 qq7 (@HeckeWeil.Money.payLeft 1600 _ _ qq607 qq7 (@HeckeWeil.Money.payLeft 1600 _ qq606 qq637 qq7
       (@HeckeWeil.Money.payLeaf 900 1600 qq7)))
     have qq654 := fun (qq632 : qq70 = qq71) (qq633 : qq73 = qq71) (qq634 : qq73 ≤ qq74) (qq635 : 0 < qq51) => have qq642 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq639 qq641 (HeckeWeil.Money.weakenEq _ _ qq632) :);
       have qq644 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq643 (@HeckeWeil.Money.payRight 25 qq607 _ _ qq73 qq617) (HeckeWeil.Money.flipEq _ _ qq633) :); have qq648 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq645 qq647 qq635 :);
       have qq653 := (fun (qq636 : qq74 ≤ HeckeWeil.Money.scale 64 qq7) => have qq650 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 qq607 _ _ qq74 qq619) qq649 qq636 :); have qq651 := (HeckeWeil.Money.stepLT _ _ _
       (@HeckeWeil.Money.payLe 25 _ _ _ qq73 qq74 (@HeckeWeil.Money.payRight 25 qq607 _ _ qq73 qq617) (@HeckeWeil.Money.payRight 25 qq607 _ _ qq74 qq619) qq634) (HeckeWeil.Money.stepTL _ _ _ qq648 qq650) :);
       have qq652 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq642 qq644) qq651 :); (HeckeWeil.Money.crash _ qq652 :) :); (HeckeWeil.Money.refuteLe _ _ qq653 :)
     let qq656 := HeckeWeil.Money.scale 2 qq84
     let qq657 := HeckeWeil.Money.scale 2 qq100
     let qq693 := HeckeWeil.Money.scale 3581218816000000 qq77
     let qq694 := HeckeWeil.Money.scale 3581218816000000 (Real.log 1) + qq693
     let qq695 := HeckeWeil.Money.scale 3646050424291328 qq92 + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq696 := qq694 + qq695
     let qq697 := HeckeWeil.Money.scale 43225847152640000 qq74
     let qq698 := qq697 + HeckeWeil.Money.scale 22234710550726316 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq699 := HeckeWeil.Money.scale 2161292357632000000 qq7
     have qq700 := HeckeWeil.Money.payRight _ _ _ qq699 _ (HeckeWeil.Money.payLeaf 0 21612923576320000 qq51)
     have qq701 := HeckeWeil.Money.payLeft _ _ _ qq696 _ (HeckeWeil.Money.payLeft _ _ _ qq698 _ qq700)
     let qq702 := HeckeWeil.Money.scale 21609342357504 qq96
     let qq703 := HeckeWeil.Money.scale 32415804145664 qq95
     let qq704 := HeckeWeil.Money.scale 32415804145664 qq88 + HeckeWeil.Money.scale 32415804145664 qq89
     let qq705 := HeckeWeil.Money.scale 32415804145664 qq86
     let qq706 := qq705 + HeckeWeil.Money.scale 32415804145664 qq85
     let qq707 := HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 10806461788160 qq110
     let qq708 := qq706 + qq707
     let qq709 := qq702 + qq703 + qq704 + qq708
     let qq710 := HeckeWeil.Money.scale 10806461788160 qq104 + HeckeWeil.Money.scale 10806461788160 qq107
     let qq711 := HeckeWeil.Money.scale 10806461788160 qq105
     let qq712 := HeckeWeil.Money.scale 10806461788160 qq102
     let qq713 := qq711 + qq712
     let qq714 := qq710 + qq713
     let qq715 := HeckeWeil.Money.scale 10806461788160 qq101
     let qq716 := qq715 + HeckeWeil.Money.scale 10806461788160 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))
     let qq717 := HeckeWeil.Money.scale 21612923576320000 qq73
     let qq718 := qq717 + HeckeWeil.Money.scale 3581218816000000 qq79
     let qq719 := qq716 + qq718
     let qq720 := qq714 + qq719
     let qq721 := HeckeWeil.Money.scale 3581218816000000 qq81
     let qq722 := qq721 + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq723 := qq720 + qq722
     have qq724 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payLeft _ _ _ qq709 _ qq701)
     let qq725 := qq699 + qq581
     let qq726 := qq725 + qq698 + qq696 + qq709 + qq723
     let qq727 := qq699 + HeckeWeil.Money.scale 21612923576320000 qq51
     let qq728 := qq727 + qq698 + qq696 + qq709
     let qq729 := qq728 + qq723
     have qq730 := HeckeWeil.Money.payScale 21612923576320000 1 qq726 qq729 qq51 qq724
     have qq731 := HeckeWeil.Money.payLeft _ _ _ qq696 _ (@HeckeWeil.Money.payLeft 2161292357632000000 qq725 _ qq698 qq7 (@HeckeWeil.Money.payLeft 2161292357632000000 qq699 _ qq581 qq7
       (@HeckeWeil.Money.payLeaf 2161292357632000000 2161292357632000000 qq7)))
     have qq732 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payLeft _ _ _ qq709 _ qq731)
     let qq733 := HeckeWeil.Money.scale 4322584715264000000 qq7 + qq581
     let qq734 := qq733 + qq698
     let qq735 := qq734 + qq696
     have qq736 := HeckeWeil.Money.payScale 21612923576320000 100 qq726 (qq735 + qq709 + qq723) qq7 qq732
     have qq738 := HeckeWeil.Money.payLeft _ _ _ qq708 _ (@HeckeWeil.Money.payLeft 21609342357504 _ _ qq704 qq96 (@HeckeWeil.Money.payLeft 21609342357504 _ qq702 qq703 qq96 (@HeckeWeil.Money.payLeaf 0 21609342357504 qq96)))
     have qq739 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payRight _ _ _ qq735 _ qq738)
     have qq740 := HeckeWeil.Money.payRight _ _ _ qq734 _ (@HeckeWeil.Money.payRight 64828027072512 qq695 _ qq694 qq92 (@HeckeWeil.Money.payLeft 64828027072512 _ _ _ qq92 (@HeckeWeil.Money.payLeaf 3646050424291328 64828027072512 qq92)))
     let qq741 := HeckeWeil.Money.scale 0 qq96 + qq703
     let qq742 := qq741 + qq704 + qq708
     have qq743 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payLeft _ _ _ qq742 _ qq740)
     let qq744 := qq734 + (qq694 + (HeckeWeil.Money.scale 3710878451363840 qq92 + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + qq742 + qq723
     have qq745 := HeckeWeil.Money.payScale 21609342357504 3 (qq735 + qq742 + qq723) qq744 qq92 qq743
     have qq747 := HeckeWeil.Money.payLeaf 3646046843072512 64831608291328 qq92
     have qq748 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq747
     have qq749 := HeckeWeil.Money.payRight _ _ _ qq734 _ (HeckeWeil.Money.payRight _ _ _ qq694 _ qq748)
     have qq750 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payLeft _ _ _ qq742 _ qq749)
     let qq751 := HeckeWeil.Money.scale 3646046843072512 qq92
     let qq752 := qq751 + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq753 := qq694 + qq752
     let qq754 := qq734 + qq753
     have qq755 := HeckeWeil.Money.payScale 32415804145664 2 (qq754 + qq742 + qq723) qq744 qq92 qq750
     have qq756 := HeckeWeil.Money.payLeft _ _ _ qq708 _ (@HeckeWeil.Money.payRight 32415804145664 qq704 _ qq741 qq89 (@HeckeWeil.Money.payRight 32415804145664 _ _ _ qq89 (@HeckeWeil.Money.payLeaf 32415804145664 32415804145664 qq89)))
     have qq757 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payRight _ _ _ qq754 _ qq756)
     have qq759 := HeckeWeil.Money.payLeft _ _ _ qq753 _ (@HeckeWeil.Money.payRight 43225847152640000 _ qq698 qq733 qq74 (@HeckeWeil.Money.payLeft 43225847152640000 _ qq697 _ qq74 (@HeckeWeil.Money.payLeaf 0 43225847152640000 qq74)))
     let qq760 := HeckeWeil.Money.scale 64831608291328 qq89
     let qq761 := qq741 + (HeckeWeil.Money.scale 32415804145664 qq88 + qq760)
     let qq762 := qq761 + qq708
     have qq763 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq759)
     let qq764 := qq733 + (HeckeWeil.Money.scale 0 qq74 + HeckeWeil.Money.scale 22234710550726316 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq753
     let qq765 := qq764 + qq762
     have qq766 := HeckeWeil.Money.payScale 10806461788160 4000 (qq765 + qq723) (qq754 + qq762 + qq723) qq74 qq763
     have qq767 := HeckeWeil.Money.payRight _ _ _ qq761 _ (@HeckeWeil.Money.payRight 10806461788160 qq707 _ qq706 qq110 (@HeckeWeil.Money.payRight 10806461788160 _ _ _ qq110 (@HeckeWeil.Money.payLeaf 10806461788160 10806461788160 qq110)))
     have qq768 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payRight _ _ _ qq764 _ qq767)
     have qq771 := HeckeWeil.Money.payLeft _ _ _ qq719 _ (@HeckeWeil.Money.payLeft 10806461788160 _ qq710 qq713 qq104 (@HeckeWeil.Money.payLeft 10806461788160 _ _ _ qq104 (@HeckeWeil.Money.payLeaf 0 10806461788160 qq104)))
     have qq772 := HeckeWeil.Money.payRight _ _ _ (qq764 + (qq761 + (qq706 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 21612923576320 qq110)))) _
       (HeckeWeil.Money.payLeft _ _ _ qq722 _ qq771)
     have qq774 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq104) _ (HeckeWeil.Money.payLeaf 0 10806461788160 qq107)
     have qq775 := HeckeWeil.Money.payLeft _ _ _ qq719 _ (HeckeWeil.Money.payLeft _ _ _ qq713 _ qq774)
     have qq776 := HeckeWeil.Money.payRight _ _ _ qq765 _ (HeckeWeil.Money.payLeft _ _ _ qq722 _ qq775)
     have qq777 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 22234710550726316 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 21612923576320000 qq74)
     have qq778 := HeckeWeil.Money.payLeft _ _ _ qq753 _ (HeckeWeil.Money.payRight _ _ _ qq733 _ qq777)
     let qq779 := HeckeWeil.Money.scale 0 qq104 + HeckeWeil.Money.scale 0 qq107 + qq713
     let qq780 := qq779 + qq719 + qq722
     have qq781 := HeckeWeil.Money.payLeft _ _ _ qq780 _ (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq778)
     let qq782 := HeckeWeil.Money.scale 21612923576320000 qq74
     let qq783 := qq782 + HeckeWeil.Money.scale 22234710550726316 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq784 := qq733 + qq783 + qq753 + qq762 + qq780
     have qq785 := HeckeWeil.Money.payScale 10806461788160 2000 (qq765 + qq780) qq784 qq74 qq781
     have qq787 := HeckeWeil.Money.payLeft _ _ _ qq783 _ (@HeckeWeil.Money.payLeft 2161292357632000000 qq699 _ qq581 qq7 (@HeckeWeil.Money.payLeaf 2161292357632000000 2161292357632000000 qq7))
     have qq788 := HeckeWeil.Money.payLeft _ _ _ qq762 _ (HeckeWeil.Money.payLeft _ _ _ qq753 _ qq787)
     let qq789 := qq725 + qq783
     let qq790 := qq789 + qq753 + qq762
     have qq791 := HeckeWeil.Money.payScale 21612923576320000 100 (qq790 + qq780) qq784 qq7 (HeckeWeil.Money.payLeft _ _ _ qq780 _ qq788)
     have qq792 := HeckeWeil.Money.payRight _ _ _ qq779 _ (@HeckeWeil.Money.payRight 21612923576320000 qq718 _ qq716 qq73 (@HeckeWeil.Money.payLeft 21612923576320000 qq717 _ _ qq73
       (@HeckeWeil.Money.payLeaf 21612923576320000 21612923576320000 qq73)))
     have qq793 := HeckeWeil.Money.payRight _ _ _ qq790 _ (HeckeWeil.Money.payLeft _ _ _ qq722 _ qq792)
     have qq795 := HeckeWeil.Money.payRight _ _ _ qq789 _ (@HeckeWeil.Money.payLeft 3419139795271680 _ qq694 qq752 _ (@HeckeWeil.Money.payLeft 3419139795271680 _ _ qq693 _ (@HeckeWeil.Money.payLeaf 162079020728320 3419139795271680 _)))
     let qq796 := HeckeWeil.Money.scale 43225847152640000 qq73 + HeckeWeil.Money.scale 3581218816000000 qq79
     have qq797 := HeckeWeil.Money.payLeft _ _ _ (qq779 + (qq716 + qq796) + qq722) _ (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq795)
     have qq800 := HeckeWeil.Money.payRight _ _ _ qq779 _ (@HeckeWeil.Money.payLeft 10806461788160 _ qq716 qq796 _ (@HeckeWeil.Money.payRight 10806461788160 _ _ qq715 _ (@HeckeWeil.Money.payLeaf 0 10806461788160 _)))
     let qq801 := HeckeWeil.Money.scale 162079020728320 (Real.log 1) + qq693 + qq752
     let qq802 := qq789 + qq801 + qq762
     have qq803 := HeckeWeil.Money.payRight _ _ _ qq802 _ (HeckeWeil.Money.payLeft _ _ _ qq722 _ qq800)
     have qq804 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (@HeckeWeil.Money.payRight 10806461788160 qq783 _ qq725 _ (@HeckeWeil.Money.payRight 10806461788160 _ _ qq782 _ (@HeckeWeil.Money.payLeaf 22234710550726316 10806461788160 _)))
     let qq805 := qq715 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0)) + qq796
     let qq806 := qq779 + qq805
     let qq807 := qq806 + qq722
     have qq808 := HeckeWeil.Money.payLeft _ _ _ qq807 _ (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq804)
     let qq809 := qq725 + (qq782 + HeckeWeil.Money.scale 22245517012514476 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq810 := qq809 + qq801
     let qq811 := qq810 + qq762
     have qq812 := HeckeWeil.Money.payScale 10806461788160 1 (qq802 + qq807) (qq811 + qq807) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq808
     have qq813 := HeckeWeil.Money.payLeaf 32415804145664 10806461788160 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq814 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ (HeckeWeil.Money.payRight _ _ _ qq721 _ qq813)
     have qq815 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq814
     have qq816 := HeckeWeil.Money.payRight _ _ _ qq811 _ (HeckeWeil.Money.payRight _ _ _ qq806 _ qq815)
     have qq818 := HeckeWeil.Money.payLeaf 10806461788160 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq819 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ (HeckeWeil.Money.payRight _ _ _ qq721 _ qq818)
     have qq820 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq819
     have qq821 := HeckeWeil.Money.payRight _ _ _ qq811 _ (HeckeWeil.Money.payRight _ _ _ qq806 _ qq820)
     let qq822 := qq721 + HeckeWeil.Money.scale 10806461788160 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     let qq823 := qq822 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))
     let qq824 := qq806 + (qq823 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
     have qq825 := HeckeWeil.Money.payScale 32415804145664 1 (qq811 + qq824) (qq811 + (qq806 + (qq721 + HeckeWeil.Money.scale 43222265933824 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) qq821
     have qq826 := HeckeWeil.Money.payLeaf 0 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))
     have qq827 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq826
     have qq828 := HeckeWeil.Money.payRight _ _ _ (qq721 + HeckeWeil.Money.scale 43222265933824 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq827
     have qq829 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq828
     have qq830 := HeckeWeil.Money.payRight _ _ _ qq811 _ (HeckeWeil.Money.payRight _ _ _ qq806 _ qq829)
     have qq831 := HeckeWeil.Money.payRight _ _ _ qq761 _ (@HeckeWeil.Money.payRight 32415804145664 qq707 _ qq706 _ (@HeckeWeil.Money.payLeft 32415804145664 _ _ _ _ (@HeckeWeil.Money.payLeaf 32415804145664 32415804145664 _)))
     have qq832 := HeckeWeil.Money.payLeft _ _ _ qq824 _ (HeckeWeil.Money.payRight _ _ _ qq810 _ qq831)
     have qq834 := HeckeWeil.Money.payLeaf 0 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))
     have qq835 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq834
     have qq836 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq822 _ qq835)
     let qq837 := qq706 + (HeckeWeil.Money.scale 64831608291328 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 10806461788160 qq110)
     let qq838 := qq761 + qq837
     let qq839 := qq810 + qq838
     have qq840 := HeckeWeil.Money.payRight _ _ _ qq839 _ (HeckeWeil.Money.payRight _ _ _ qq806 _ qq836)
     have qq841 := HeckeWeil.Money.payScale 32415804145664 1 (qq839 + (qq806 + (qq822 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (qq839 + (qq806 + (qq823 + (HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) qq840
     have qq842 := HeckeWeil.Money.payLeaf 0 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
     have qq843 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ qq842
     have qq844 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq843
     have qq845 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq823 _ qq844)
     have qq846 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq841 (HeckeWeil.Money.payRight _ _ _ qq839 _ qq845)
     have qq847 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq826
     have qq848 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq822 _ qq847)
     have qq849 := HeckeWeil.Money.payRight _ _ _ qq839 _ (HeckeWeil.Money.payRight _ _ _ qq806 _ qq848)
     let qq851 := HeckeWeil.Money.scale 129663216582656 (Real.log 1) + qq693 + qq752
     have qq852 := HeckeWeil.Money.payLeaf 21564785125455532 680731887058944 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq853 := HeckeWeil.Money.payRight _ _ _ qq725 _ (HeckeWeil.Money.payRight _ _ _ qq782 _ qq852)
     have qq854 := HeckeWeil.Money.payLeft _ _ _ qq838 _ (HeckeWeil.Money.payLeft _ _ _ qq851 _ qq853)
     let qq855 := qq822 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))
     let qq856 := qq806 + (qq855 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
     let qq857 := qq725 + (qq782 + HeckeWeil.Money.scale 21564785125455532 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq858 := qq857 + qq851 + qq838
     have qq859 := HeckeWeil.Money.payScale 32415804145664 21 (qq858 + qq856) (qq809 + qq851 + qq838 + qq856) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq856 _ qq854)
     have qq860 := HeckeWeil.Money.payLeaf 129663216582656 32415804145664 (Real.log 1)
     have qq861 := HeckeWeil.Money.payLeft _ _ _ qq752 _ (HeckeWeil.Money.payLeft _ _ _ qq693 _ qq860)
     have qq862 := HeckeWeil.Money.payLeft _ _ _ qq838 _ (HeckeWeil.Money.payRight _ _ _ qq809 _ qq861)
     have qq863 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq859 (HeckeWeil.Money.payLeft _ _ _ qq856 _ qq862)
     have qq866 := HeckeWeil.Money.payLeaf 0 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))
     have qq867 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq866
     have qq868 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 97247412436992 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq867
     have qq869 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq855 _ qq868)
     have qq870 := HeckeWeil.Money.payScale 32415804145664 1 (qq858 + (qq806 + (qq855 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 97247412436992 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (qq858 + (qq806 + (qq855 + (HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 97247412436992 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) (HeckeWeil.Money.payRight _ _ _ qq858 _ qq869)
     have qq871 := HeckeWeil.Money.payLeaf 97247412436992 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq872 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7162437632000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq871
     have qq873 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq872
     have qq874 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq855 _ qq873)
     have qq875 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq870 (HeckeWeil.Money.payRight _ _ _ qq858 _ qq874)
     have qq876 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq834
     have qq877 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 97247412436992 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq822 _ qq876)
     have qq878 := HeckeWeil.Money.payRight _ _ _ qq858 _ (HeckeWeil.Money.payRight _ _ _ qq806 _ qq877)
     let qq880 := qq822 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))
     have qq881 := HeckeWeil.Money.payLeaf 0 97247412436992 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq882 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7130021827854336 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq881
     have qq883 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq882
     have qq884 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq880 _ qq883)
     have qq885 := HeckeWeil.Money.payScale 32415804145664 3 (qq858 + (qq806 + (qq880 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7130021827854336 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (qq858 + (qq806 + (qq880 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 97247412436992 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7130021827854336 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) (HeckeWeil.Money.payRight _ _ _ qq858 _ qq884)
     have qq886 := HeckeWeil.Money.payLeaf 7130021827854336 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq887 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq886
     have qq888 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 97247412436992 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq887
     have qq889 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq888
     have qq890 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq880 _ qq889)
     have qq891 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq885 (HeckeWeil.Money.payRight _ _ _ qq858 _ qq890)
     have qq892 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7130021827854336 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq867
     have qq893 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq880 _ qq892)
     have qq895 := HeckeWeil.Money.payLeaf 6481705744941056 648316082913280 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq896 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq895
     have qq897 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq896
     have qq898 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq897
     have qq899 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq880 _ qq898)
     let qq900 := HeckeWeil.Money.scale 0 (Real.log 1) + qq693
     let qq901 := qq857 + (qq900 + qq752) + qq838
     let qq902 := qq806 + (qq880 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7130021827854336 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
     have qq903 := HeckeWeil.Money.payScale 129663216582656 5 (qq901 + (qq806 + (qq880 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 6481705744941056 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (qq901 + qq902) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
       (HeckeWeil.Money.payRight _ _ _ qq901 _ qq899)
     have qq904 := HeckeWeil.Money.payRight _ _ _ qq857 _ (@HeckeWeil.Money.payLeft 129663216582656 qq900 _ qq752 _ (@HeckeWeil.Money.payLeft 129663216582656 _ _ qq693 _ (@HeckeWeil.Money.payLeaf 0 129663216582656 _)))
     have qq905 := HeckeWeil.Money.payLeft _ _ _ qq902 _ (HeckeWeil.Money.payLeft _ _ _ qq838 _ qq904)
     have qq906 := HeckeWeil.Money.payLeaf 0 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq907 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6481705744941056 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq906
     have qq908 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq907
     have qq909 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq880 _ qq908)
     have qq911 := HeckeWeil.Money.payRight _ _ _ qq857 _ (@HeckeWeil.Money.payRight 3581218816000000 _ qq752 qq900 _ (@HeckeWeil.Money.payRight 3581218816000000 _ _ qq751 _ (@HeckeWeil.Money.payLeaf 0 3581218816000000 _)))
     let qq912 := qq806 + (qq880 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 6481705744941056 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
     have qq913 := HeckeWeil.Money.payLeft _ _ _ qq912 _ (HeckeWeil.Money.payLeft _ _ _ qq838 _ qq911)
     have qq914 := HeckeWeil.Money.payLeaf 6481705744941056 7162437632000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq915 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq914
     have qq916 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq915
     have qq917 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq916
     have qq918 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq880 _ qq917)
     let qq919 := qq751 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq920 := qq900 + qq919
     let qq921 := qq857 + qq920 + qq838
     let qq922 := qq880 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 13644143376941056 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq923 := qq806 + qq922
     let qq924 := qq921 + qq923
     have qq925 := HeckeWeil.Money.payScale 3581218816000000 2 (qq921 + qq912) qq924 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq921 _ qq918)
     have qq926 := HeckeWeil.Money.payLeaf 3581218816000000 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq927 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 13644143376941056 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq926
     have qq928 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq927
     have qq929 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq928
     have qq930 := HeckeWeil.Money.payRight _ _ _ qq806 _ (HeckeWeil.Money.payRight _ _ _ qq880 _ qq929)
     have qq931 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq925 (HeckeWeil.Money.payRight _ _ _ qq921 _ qq930)
     have qq935 := HeckeWeil.Money.payLeaf 21564785125455532 7162437632000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq936 := HeckeWeil.Money.payRight _ _ _ qq725 _ (HeckeWeil.Money.payRight _ _ _ qq782 _ qq935)
     have qq937 := HeckeWeil.Money.payLeft _ _ _ qq838 _ (HeckeWeil.Money.payLeft _ _ _ qq920 _ qq936)
     let qq938 := qq725 + (qq782 + HeckeWeil.Money.scale 28727222757455532 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq939 := HeckeWeil.Money.payScale 3581218816000000 2 qq924 (qq938 + qq920 + qq838 + qq923) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq923 _ qq937)
     have qq940 := HeckeWeil.Money.payLeaf 0 3581218816000000 (Real.log 1)
     have qq941 := HeckeWeil.Money.payLeft _ _ _ qq919 _ (HeckeWeil.Money.payLeft _ _ _ qq693 _ qq940)
     have qq942 := HeckeWeil.Money.payLeft _ _ _ qq838 _ (HeckeWeil.Money.payRight _ _ _ qq938 _ qq941)
     have qq943 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq939 (HeckeWeil.Money.payLeft _ _ _ qq923 _ qq942)
     have qq945 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq104 + HeckeWeil.Money.scale 0 qq107) _ (@HeckeWeil.Money.payLeft 10806461788160 _ qq711 qq712 qq105 (@HeckeWeil.Money.payLeaf 0 10806461788160 qq105))
     have qq946 := HeckeWeil.Money.payLeft _ _ _ qq922 _ (HeckeWeil.Money.payLeft _ _ _ qq805 _ qq945)
     let qq947 := qq938 + (qq694 + qq919)
     let qq948 := qq947 + qq838
     have qq949 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq105 + qq712) _ qq774
     have qq950 := HeckeWeil.Money.payLeft _ _ _ qq922 _ (HeckeWeil.Money.payLeft _ _ _ qq805 _ qq949)
     have qq951 := HeckeWeil.Money.payLeft _ _ _ qq837 _ (@HeckeWeil.Money.payRight 10806461788160 _ _ qq741 qq88 (@HeckeWeil.Money.payLeft 10806461788160 _ _ qq760 qq88 (@HeckeWeil.Money.payLeaf 32415804145664 10806461788160 qq88)))
     have qq952 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq104 + HeckeWeil.Money.scale 10806461788160 qq107 + (HeckeWeil.Money.scale 0 qq105 + qq712) + qq805 + qq922) _ (HeckeWeil.Money.payRight _ _ _ qq947 _ qq951)
     have qq953 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq948 _ qq950) qq952
     have qq955 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq105) _ (HeckeWeil.Money.payLeaf 0 10806461788160 qq102)
     have qq956 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq104 + HeckeWeil.Money.scale 10806461788160 qq107) _ qq955
     have qq957 := HeckeWeil.Money.payLeft _ _ _ qq922 _ (HeckeWeil.Money.payLeft _ _ _ qq805 _ qq956)
     let qq958 := qq947 + (qq741 + (HeckeWeil.Money.scale 43222265933824 qq88 + qq760) + qq837)
     have qq959 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10806461788160 qq107) _ (HeckeWeil.Money.payLeaf 0 10806461788160 qq104)
     have qq960 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq105 + HeckeWeil.Money.scale 0 qq102) _ qq959
     have qq961 := HeckeWeil.Money.payLeft _ _ _ qq922 _ (HeckeWeil.Money.payLeft _ _ _ qq805 _ qq960)
     have qq962 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq102) _ (HeckeWeil.Money.payLeaf 0 10806461788160 qq105)
     have qq963 := HeckeWeil.Money.payLeft _ _ _ qq805 _ (HeckeWeil.Money.payRight _ _ _ qq710 _ qq962)
     have qq964 := HeckeWeil.Money.payRight _ _ _ qq958 _ (HeckeWeil.Money.payLeft _ _ _ qq922 _ qq963)
     have qq965 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq958 _ qq961) qq964
     let qq967 := qq710 + (qq711 + HeckeWeil.Money.scale 0 qq102)
     have qq968 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))) _ (HeckeWeil.Money.payLeaf 0 10806461788160 qq101)
     have qq969 := HeckeWeil.Money.payRight _ _ _ qq967 _ (HeckeWeil.Money.payLeft _ _ _ qq796 _ qq968)
     have qq970 := HeckeWeil.Money.payRight _ _ _ qq958 _ (HeckeWeil.Money.payLeft _ _ _ qq922 _ qq969)
     have qq971 := HeckeWeil.Money.payLeaf 0 10806461788160 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))
     have qq972 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq101) _ qq971
     have qq973 := HeckeWeil.Money.payRight _ _ _ qq967 _ (HeckeWeil.Money.payLeft _ _ _ qq796 _ qq972)
     have qq974 := HeckeWeil.Money.payRight _ _ _ qq958 _ (HeckeWeil.Money.payLeft _ _ _ qq922 _ qq973)
     let qq975 := HeckeWeil.Money.scale 0 qq101 + HeckeWeil.Money.scale 10806461788160 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))
     let qq976 := qq975 + qq796
     have qq977 := HeckeWeil.Money.payLeft _ _ _ qq976 _ (@HeckeWeil.Money.payRight 10806461788160 _ qq713 qq710 qq102 (@HeckeWeil.Money.payRight 10806461788160 _ qq712 qq711 qq102 (HeckeWeil.Money.payLeaf 0 10806461788160 qq102)))
     have qq978 := HeckeWeil.Money.payRight _ _ _ qq958 _ (HeckeWeil.Money.payLeft _ _ _ qq922 _ qq977)
     have qq981 := HeckeWeil.Money.payLeaf 10806461788160 21609342357504 qq95
     have qq982 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq96) _ qq981
     have qq983 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 43222265933824 qq88 + qq760) _ qq982
     have qq984 := HeckeWeil.Money.payRight _ _ _ qq947 _ (HeckeWeil.Money.payLeft _ _ _ qq837 _ qq983)
     let qq985 := qq714 + qq976
     let qq986 := qq985 + qq922
     have qq987 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10806461788160 qq95) _ (HeckeWeil.Money.payLeaf 0 21609342357504 qq96)
     have qq988 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 43222265933824 qq88 + qq760) _ qq987
     have qq989 := HeckeWeil.Money.payRight _ _ _ qq947 _ (HeckeWeil.Money.payLeft _ _ _ qq837 _ qq988)
     have qq990 := HeckeWeil.Money.payLeaf 43222265933824 21609342357504 qq88
     let qq991 := qq702 + HeckeWeil.Money.scale 10806461788160 qq95
     have qq992 := HeckeWeil.Money.payRight _ _ _ qq991 _ (HeckeWeil.Money.payLeft _ _ _ qq760 _ qq990)
     have qq993 := HeckeWeil.Money.payRight _ _ _ qq947 _ (HeckeWeil.Money.payLeft _ _ _ qq837 _ qq992)
     have qq994 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq986 _ qq989) (HeckeWeil.Money.payLeft _ _ _ qq986 _ qq993)
     have qq996 := HeckeWeil.Money.payRight _ _ _ qq938 _ (@HeckeWeil.Money.payRight 3581218816000000 _ qq919 qq694 qq92 (@HeckeWeil.Money.payLeft 3581218816000000 _ qq751 _ qq92
       (@HeckeWeil.Money.payLeaf 64828027072512 3581218816000000 qq92)))
     let qq997 := qq991 + (HeckeWeil.Money.scale 64831608291328 qq88 + qq760) + qq837
     have qq998 := HeckeWeil.Money.payLeft _ _ _ qq986 _ (HeckeWeil.Money.payLeft _ _ _ qq997 _ qq996)
     have qq999 := HeckeWeil.Money.payLeaf 0 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq1000 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64828027072512 qq92) _ qq999
     have qq1001 := HeckeWeil.Money.payRight _ _ _ qq938 _ (HeckeWeil.Money.payRight _ _ _ qq694 _ qq1000)
     have qq1002 := HeckeWeil.Money.payLeft _ _ _ qq986 _ (HeckeWeil.Money.payLeft _ _ _ qq997 _ qq1001)
     have qq1003 := HeckeWeil.Money.payLeaf 3581218816000000 3581218816000000 qq77
     have qq1004 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3581218816000000 (Real.log 1)) _ qq1003
     have qq1005 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 64828027072512 qq92 + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq1004
     have qq1006 := HeckeWeil.Money.payLeft _ _ _ qq997 _ (HeckeWeil.Money.payRight _ _ _ qq938 _ qq1005)
     have qq1007 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1002 (HeckeWeil.Money.payLeft _ _ _ qq986 _ qq1006)
     have qq1009 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10806461788160 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payLeaf 0 3581218816000000 qq81)
     have qq1010 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq1009
     have qq1011 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 13644143376941056 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1010
     let qq1012 := HeckeWeil.Money.scale 3581218816000000 (Real.log 1) + HeckeWeil.Money.scale 7162437632000000 qq77
     let qq1013 := qq938 + (qq1012 + (HeckeWeil.Money.scale 64828027072512 qq92 + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + qq997
     have qq1014 := HeckeWeil.Money.payRight _ _ _ qq1013 _ (HeckeWeil.Money.payRight _ _ _ qq985 _ qq1011)
     let qq1015 := qq394 + HeckeWeil.Money.scale 10806461788160 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))
     let qq1016 := qq985 + (qq1015 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 13644143376941056 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
     let qq1017 := qq1013 + qq1016
     have qq1018 := HeckeWeil.Money.payScale 3581218816 1000000 qq1017 (qq1013 + qq986) qq81 qq1014
     have qq1019 := HeckeWeil.Money.payRight _ _ _ qq938 _ (@HeckeWeil.Money.payRight 3581222397218816 _ qq695 qq1012 qq92 (@HeckeWeil.Money.payLeft 3581222397218816 _ _ _ qq92
       (@HeckeWeil.Money.payLeaf 64828027072512 3581222397218816 qq92)))
     have qq1020 := HeckeWeil.Money.payLeft _ _ _ qq1016 _ (HeckeWeil.Money.payLeft _ _ _ qq997 _ qq1019)
     let qq1021 := qq1012 + qq695
     let qq1022 := qq938 + qq1021
     have qq1023 := HeckeWeil.Money.payScale 3581218816 1000001 qq1017 (qq1022 + qq997 + qq1016) qq92 qq1020
     have qq1025 := HeckeWeil.Money.payLeft _ _ _ qq837 _ (@HeckeWeil.Money.payRight 32415804145664 qq704 _ qq991 qq88 (@HeckeWeil.Money.payLeft 32415804145664 _ _ _ qq88 (@HeckeWeil.Money.payLeaf 32415804145664 32415804145664 qq88)))
     have qq1026 := HeckeWeil.Money.payLeft _ _ _ qq1016 _ (HeckeWeil.Money.payRight _ _ _ qq1022 _ qq1025)
     have qq1027 := HeckeWeil.Money.payLeaf 32415804145664 32415804145664 qq89
     have qq1028 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64831608291328 qq88) _ qq1027
     have qq1029 := HeckeWeil.Money.payLeft _ _ _ qq837 _ (HeckeWeil.Money.payRight _ _ _ qq991 _ qq1028)
     have qq1030 := HeckeWeil.Money.payLeft _ _ _ qq1016 _ (HeckeWeil.Money.payRight _ _ _ qq1022 _ qq1029)
     have qq1031 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1026 qq1030
     let qq1032 := qq991 + qq704
     have qq1033 := HeckeWeil.Money.payLeaf 32415804145664 32415804145664 qq86
     have qq1034 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 qq85) _ qq1033
     have qq1035 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 64831608291328 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 10806461788160 qq110) _ qq1034
     have qq1036 := HeckeWeil.Money.payRight _ _ _ qq1022 _ (HeckeWeil.Money.payRight _ _ _ qq1032 _ qq1035)
     have qq1039 := HeckeWeil.Money.payRight _ _ _ qq1032 _ (@HeckeWeil.Money.payRight 32415804145664 qq707 _ qq706 _ (@HeckeWeil.Money.payLeft 32415804145664 _ _ _ _ (@HeckeWeil.Money.payLeaf 32415804145664 32415804145664 _)))
     have qq1040 := HeckeWeil.Money.payLeft _ _ _ qq1016 _ (HeckeWeil.Money.payRight _ _ _ qq1022 _ qq1039)
     have qq1041 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1040 (HeckeWeil.Money.payLeft _ _ _ qq1016 _ qq1036)
     have qq1042 := HeckeWeil.Money.payRight _ _ _ qq1032 _ (@HeckeWeil.Money.payLeft 32415804145664 qq706 _ qq707 qq85 (@HeckeWeil.Money.payRight 32415804145664 _ _ qq705 qq85 (@HeckeWeil.Money.payLeaf 32415804145664 32415804145664 qq85)))
     have qq1043 := HeckeWeil.Money.payLeft _ _ _ qq1016 _ (HeckeWeil.Money.payRight _ _ _ qq1022 _ qq1042)
     have qq1045 := HeckeWeil.Money.payLeaf 7162437632000000 6481705744941056 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq1046 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1045
     have qq1047 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq1046
     have qq1048 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq1047
     have qq1049 := HeckeWeil.Money.payRight _ _ _ qq985 _ (HeckeWeil.Money.payRight _ _ _ qq1015 _ qq1048)
     let qq1050 := qq1032 + (qq705 + HeckeWeil.Money.scale 64831608291328 qq85 + qq707)
     let qq1051 := qq1022 + qq1050
     let qq1052 := qq1015 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1053 := qq985 + qq1052
     let qq1054 := qq1051 + qq1053
     have qq1055 := HeckeWeil.Money.payScale 1582447691636 4096 qq1054 (qq1051 + qq1016) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq1051 _ qq1049)
     have qq1056 := HeckeWeil.Money.payLeaf 28727222757455532 15050659995149996 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1057 := HeckeWeil.Money.payRight _ _ _ qq725 _ (HeckeWeil.Money.payRight _ _ _ qq782 _ qq1056)
     have qq1058 := HeckeWeil.Money.payLeft _ _ _ qq1050 _ (HeckeWeil.Money.payLeft _ _ _ qq1021 _ qq1057)
     let qq1059 := qq725 + (qq782 + HeckeWeil.Money.scale 43777882752605528 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1021 + qq1050
     have qq1060 := HeckeWeil.Money.payScale 1582447691636 9511 qq1054 (qq1059 + qq1053) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1053 _ qq1058)
     have qq1062 := HeckeWeil.Money.payLeaf 21612923576320000 21612923576320000 qq73
     have qq1063 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3581218816000000 qq79) _ qq1062
     have qq1064 := HeckeWeil.Money.payRight _ _ _ qq714 _ (HeckeWeil.Money.payRight _ _ _ qq975 _ qq1063)
     have qq1065 := HeckeWeil.Money.payRight _ _ _ qq1059 _ (HeckeWeil.Money.payLeft _ _ _ qq1052 _ qq1064)
     have qq1066 := HeckeWeil.Money.payLeaf 21612923576320000 21612923576320000 qq74
     have qq1067 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 43777882752605528 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1066
     have qq1068 := HeckeWeil.Money.payLeft _ _ _ qq1021 _ (HeckeWeil.Money.payRight _ _ _ qq725 _ qq1067)
     let qq1069 := qq714 + (qq975 + qq718)
     let qq1070 := qq1069 + qq1052
     have qq1071 := HeckeWeil.Money.payLeft _ _ _ qq1070 _ (HeckeWeil.Money.payLeft _ _ _ qq1050 _ qq1068)
     have qq1073 := HeckeWeil.Money.payLeft _ _ _ (qq697 + HeckeWeil.Money.scale 43777882752605528 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq700
     have qq1074 := HeckeWeil.Money.payLeft _ _ _ qq1050 _ (HeckeWeil.Money.payLeft _ _ _ qq1021 _ qq1073)
     have qq1077 := HeckeWeil.Money.payRight _ _ _ qq714 _ (@HeckeWeil.Money.payRight 3581218816000000 _ qq718 qq975 qq79 (@HeckeWeil.Money.payRight 3581218816000000 qq512 _ qq717 qq79 (@HeckeWeil.Money.payLeaf 0 3581218816000000 qq79)))
     let qq1078 := qq727 + (qq697 + HeckeWeil.Money.scale 43777882752605528 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq1079 := qq1078 + qq1021 + qq1050
     have qq1080 := HeckeWeil.Money.payRight _ _ _ qq1079 _ (HeckeWeil.Money.payLeft _ _ _ qq1052 _ qq1077)
     have qq1082 := HeckeWeil.Money.payLeaf 22290569856605528 21487312896000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1083 := HeckeWeil.Money.payRight _ _ _ qq727 _ (HeckeWeil.Money.payRight _ _ _ qq697 _ qq1082)
     have qq1084 := HeckeWeil.Money.payLeft _ _ _ qq1050 _ (HeckeWeil.Money.payLeft _ _ _ qq696 _ qq1083)
     let qq1085 := qq714 + (qq975 + (qq717 + qq512))
     let qq1086 := qq880 + (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1087 := qq1085 + qq1086
     let qq1088 := qq727 + (qq697 + HeckeWeil.Money.scale 22290569856605528 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq696
     have qq1089 := HeckeWeil.Money.payScale 3581218816000000 6 (qq1088 + qq1050 + qq1087) (qq1078 + qq696 + qq1050 + qq1087) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1087 _ qq1084)
     have qq1090 := HeckeWeil.Money.payLeft _ _ _ qq1087 _ (@HeckeWeil.Money.payLeft 3581218816000000 _ _ qq1050 qq77 (@HeckeWeil.Money.payRight 3581218816000000 qq696 qq1021 qq1078 qq77
       (@HeckeWeil.Money.payLeft 3581218816000000 qq694 qq1012 qq695 qq77 qq1004)))
     have qq1091 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1089 qq1090
     have qq1093 := HeckeWeil.Money.payLeaf 22258154052459864 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1094 := HeckeWeil.Money.payRight _ _ _ qq727 _ (HeckeWeil.Money.payRight _ _ _ qq697 _ qq1093)
     let qq1095 := qq1032 + qq708
     have qq1096 := HeckeWeil.Money.payLeft _ _ _ qq1095 _ (HeckeWeil.Money.payLeft _ _ _ qq696 _ qq1094)
     let qq1097 := qq1069 + qq1086
     let qq1098 := qq727 + (qq697 + HeckeWeil.Money.scale 22258154052459864 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq696
     have qq1099 := HeckeWeil.Money.payScale 32415804145664 1 (qq1098 + qq1095 + qq1097) (qq1088 + qq1095 + qq1097) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1097 _ qq1096)
     have qq1100 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1099 (@HeckeWeil.Money.payLeft 32415804145664 _ _ qq1097 qq85 (@HeckeWeil.Money.payRight 32415804145664 qq1095 qq1050 qq1088 qq85 qq1042))
     have qq1101 := HeckeWeil.Money.payLeft _ _ _ qq708 _ (@HeckeWeil.Money.payLeft 32415804145664 qq991 _ qq704 qq95 (@HeckeWeil.Money.payRight 32415804145664 _ _ qq702 qq95 (@HeckeWeil.Money.payLeaf 10806461788160 32415804145664 qq95)))
     have qq1102 := HeckeWeil.Money.payLeft _ _ _ qq1097 _ (HeckeWeil.Money.payRight _ _ _ qq1098 _ qq1101)
     have qq1104 := HeckeWeil.Money.payLeft _ _ _ qq708 _ (@HeckeWeil.Money.payLeft 10806461788160 _ _ qq704 qq95 (@HeckeWeil.Money.payRight 10806461788160 qq703 _ qq702 qq95 (@HeckeWeil.Money.payLeaf 32415804145664 10806461788160 qq95)))
     have qq1105 := HeckeWeil.Money.payLeft _ _ _ qq1097 _ (HeckeWeil.Money.payRight _ _ _ qq1098 _ qq1104)
     have qq1106 := HeckeWeil.Money.payLeaf 22258154052459864 10806461788160 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1107 := HeckeWeil.Money.payRight _ _ _ qq727 _ (HeckeWeil.Money.payRight _ _ _ qq697 _ qq1106)
     have qq1108 := HeckeWeil.Money.payLeft _ _ _ qq709 _ (HeckeWeil.Money.payLeft _ _ _ qq696 _ qq1107)
     let qq1109 := qq727 + (qq697 + HeckeWeil.Money.scale 22268960514248024 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq696 + qq709
     have qq1110 := HeckeWeil.Money.payScale 10806461788160 1 (qq1098 + qq709 + qq1097) (qq1109 + qq1097) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1097 _ qq1108)
     have qq1111 := HeckeWeil.Money.payLeft _ _ _ qq1086 _ (@HeckeWeil.Money.payRight 10806461788160 _ qq719 qq714 qq101 (@HeckeWeil.Money.payLeft 10806461788160 qq975 qq716 qq718 qq101
       (@HeckeWeil.Money.payLeft 10806461788160 _ qq715 _ qq101 (HeckeWeil.Money.payLeaf 0 10806461788160 qq101))))
     have qq1112 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1110 (HeckeWeil.Money.payRight _ _ _ qq1109 _ qq1111)
     have qq1118 := fun (qq1113 : qq113 ≤ qq95) (qq1114 : 0 < qq63) => have qq1117 := (fun (qq1115 : qq63 < qq656) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ qq63 qq95 (HeckeWeil.Money.Bridge.right qq63) _ qq656 qq113
       (@HeckeWeil.Money.Bridge.dyadic _ qq84 qq85 (@HeckeWeil.Money.Bridge.right qq84) 1) qq1114 qq1115) qq1113 :); (HeckeWeil.Money.refuteLt _ _ qq1117 :)
     have qq1122 := HeckeWeil.Money.payLeft _ _ _ qq696 _ (@HeckeWeil.Money.payRight 34249963521708 qq698 _ qq727 _ (@HeckeWeil.Money.payRight 34249963521708 _ _ qq697 _ (@HeckeWeil.Money.payLeaf 22234710550726316 34249963521708 _)))
     let qq1123 := qq720 + qq1086
     have qq1124 := HeckeWeil.Money.payLeft _ _ _ qq1123 _ (HeckeWeil.Money.payLeft _ _ _ qq709 _ qq1122)
     let qq1125 := qq728 + qq1123
     have qq1126 := HeckeWeil.Money.payScale 5275718349 6492 qq1125 (qq1109 + qq1123) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1124
     have qq1127 := HeckeWeil.Money.payLeaf 10806461788160 21609342357504 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq1128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ (HeckeWeil.Money.payRight _ _ _ qq721 _ qq1127)
     have qq1129 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32415804145664 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 32415804145664 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 129663216582656 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 7162437632000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 3581218816000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1128
     have qq1130 := HeckeWeil.Money.payRight _ _ _ qq728 _ (HeckeWeil.Money.payRight _ _ _ qq720 _ qq1129)
     have qq1131 := HeckeWeil.Money.payScale 5275718349 4096 qq1125 qq729 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) qq1130
     have qq1138 := fun (qq655 : qq109 = qq109 → qq63 < qq109 → qq656 ≤ qq63 → qq63 ≤ qq657) (qq658 : qq78 < qq79) (qq659 : qq79 ≤ qq81) (qq660 : qq85 = qq87) (qq661 : qq86 = qq90) (qq662 : qq91 = qq93) (qq663 : qq92 = qq94)
       (qq664 : 0 < qq51) (qq665 : qq95 = qq97) (qq666 : 0 < qq63) (qq667 : qq101 = qq103) (qq668 : qq102 = qq106) (qq669 : qq105 = qq108) (qq670 : qq73 ≤ qq74) (qq671 : HeckeWeil.Money.scale 6492 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) (qq672 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq673 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq674 : Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (qq675 : Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1) (qq676 : Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (qq677 : Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) (qq678 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq679 : Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) (qq680 : Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) (qq681 : Real.log (HeckeWeil.Money.NormLemma.qp 5 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
       (qq682 : Real.log 1 = 0) (qq683 : qq63 < qq109) (qq684 : qq73 = qq71) (qq685 : qq109 = qq109) (qq686 : qq107 = HeckeWeil.Money.scale 2000 qq74) (qq687 : qq104 = -qq110) (qq688 : qq110 = HeckeWeil.Money.scale 4000 qq74)
       (qq689 : qq89 = qq111) (qq690 : qq96 = qq112) (qq691 : qq70 = qq71) => have qq737 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq730 qq736 (HeckeWeil.Money.weakenEq _ _ qq691) :); have qq746 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq739 qq745
       (HeckeWeil.Money.weakenEq _ _ qq690) :); have qq758 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq755 qq757 (HeckeWeil.Money.flipEq _ _ qq689) :); have qq769 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq766 qq768
       (HeckeWeil.Money.flipEq _ _ qq688) :); have qq770 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq737 qq746) (HeckeWeil.Money.stepLL _ _ _ qq758 qq769) :); have qq773 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq772
       (@HeckeWeil.Money.payNeg 10806461788160 _ _ qq110 (@HeckeWeil.Money.payLeft 10806461788160 qq765 _ _ qq110 (HeckeWeil.Money.payRight _ _ _ qq764 _ qq767))) (HeckeWeil.Money.weakenEq _ _ qq687) :);
       have qq786 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq776 qq785 (HeckeWeil.Money.weakenEq _ _ qq686) :); have qq794 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq791 qq793 (HeckeWeil.Money.flipEq _ _ qq684) :);
       have qq798 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq797 (@HeckeWeil.Money.payZero 3419139795271680 _) (HeckeWeil.Money.weakenEq _ _ qq682) :); have qq799 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq773 qq786)
       (HeckeWeil.Money.stepLL _ _ _ qq794 qq798) :); have qq817 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq803 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq812 qq816) (@HeckeWeil.Money.weakenEq _ _ qq681) :);
       have qq833 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq825 qq830) qq832 (@HeckeWeil.Money.flipEq _ _ qq680) :); have qq850 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq846 qq849
       (@HeckeWeil.Money.flipEq _ _ qq679) :); have qq864 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq863 (@HeckeWeil.Money.payRight 32415804145664 qq856 _ qq858 _ (@HeckeWeil.Money.payRight 32415804145664 _ _ qq806 _
       (@HeckeWeil.Money.payRight 32415804145664 _ _ qq855 _ qq844))) (@HeckeWeil.Money.flipEq _ _ qq678) :); have qq865 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq817 qq833)
       (HeckeWeil.Money.stepLL _ _ _ qq850 qq864) :); have qq879 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq875 qq878 (@HeckeWeil.Money.flipEq _ _ qq677) :); have qq894 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq891
       (HeckeWeil.Money.payRight _ _ _ qq858 _ qq893) (@HeckeWeil.Money.flipEq _ _ qq676) :); have qq910 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq903 qq905) (HeckeWeil.Money.payRight _ _ _ qq901 _ qq909)
       (@HeckeWeil.Money.flipEq _ _ qq675) :); have qq932 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq913 qq931 (@HeckeWeil.Money.weakenEq _ _ qq674) :); have qq933 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq879 qq894)
       (HeckeWeil.Money.stepLL _ _ _ qq910 qq932) :); have qq934 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq770 qq799) (HeckeWeil.Money.stepLL _ _ _ qq865 qq933) :); have qq944 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq921 _ qq930) qq943 (@HeckeWeil.Money.weakenEq _ _ qq673) :); have qq954 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq948 _ qq946) qq953
       (HeckeWeil.Money.weakenEq _ _ qq669) :); have qq966 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq958 _ qq957) qq965 (HeckeWeil.Money.weakenEq _ _ qq668) :);
       have qq979 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq970 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq974 qq978) (HeckeWeil.Money.weakenEq _ _ qq667) :); have qq980 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq944 qq954)
       (HeckeWeil.Money.stepLL _ _ _ qq966 qq979) :); have qq995 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq986 _ qq984) qq994 (HeckeWeil.Money.weakenEq _ _ qq665) :);
       have qq1008 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq998 qq1007 (HeckeWeil.Money.weakenEq _ _ qq663) :); have qq1024 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1018 qq1023 (HeckeWeil.Money.weakenEq _ _ qq662) :);
       have qq1037 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1031 (HeckeWeil.Money.payLeft _ _ _ qq1016 _ qq1036) (HeckeWeil.Money.flipEq _ _ qq661) :); have qq1038 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq995 qq1008)
       (HeckeWeil.Money.stepLL _ _ _ qq1024 qq1037) :); have qq1044 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1041 qq1043 (HeckeWeil.Money.flipEq _ _ qq660) :); have qq1061 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1055 qq1060 qq672 :);
       have qq1072 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1065 qq1071 qq670 :); have qq1075 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 21612923576320000 _) (HeckeWeil.Money.payLeft _ _ _ qq1070 _ qq1074) qq664 :);
       have qq1076 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1044 qq1061) (HeckeWeil.Money.stepLT _ _ _ qq1072 qq1075) :); have qq1081 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1080
       (@HeckeWeil.Money.payRight 3581218816000000 _ _ qq1079 qq81 (@HeckeWeil.Money.payRight 3581218816000000 qq1052 _ _ qq81 (@HeckeWeil.Money.payLeft 3581218816000000 qq1015 qq880 _ qq81 qq1010))) qq659 :);
       have qq1092 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1091 (@HeckeWeil.Money.payRight 3581218816000000 qq1087 _ _ qq79 (@HeckeWeil.Money.payLeft 3581218816000000 qq1085 qq1069 qq1086 qq79 qq1077)) qq658 :);
       have qq1132 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1126 qq1131 qq671 :); have qq1137 := (fun (qq692 : qq113 ≤ qq95) => have qq1103 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1100 qq1102 qq692 :); have qq1119 := (qq655 qq685 qq683
       (HeckeWeil.Money.protectCut _ qq1118 qq692 qq666) :); have qq1120 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq63) _ qq657 _ (@HeckeWeil.Money.Bridge.dyadic _ qq100 qq101
       (@HeckeWeil.Money.Bridge.right qq100) 1) qq666 qq1119 :); have qq1121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1105 qq1112 qq1120 :); have qq1133 := (HeckeWeil.Money.stepLL _ _ _ qq1103 (HeckeWeil.Money.stepLL _ _ _ qq1121 qq1132) :);
       have qq1134 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq1081 qq1092) qq1133 :); have qq1135 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq980 qq1038)
       (HeckeWeil.Money.stepTT _ _ _ qq1076 qq1134) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq934 qq1135) :) :); (HeckeWeil.Money.refuteLe _ _ qq1137 :)
     have qq1143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq109 + HeckeWeil.Money.scale 2 qq63) _ (@HeckeWeil.Money.payLeft 2 qq656 _ qq657 qq84 (@HeckeWeil.Money.payLeaf 2 2 qq84))
     have qq1144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq84) _ (HeckeWeil.Money.payLeaf 2 2 qq100)
     have qq1145 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq109 + HeckeWeil.Money.scale 2 qq63) _ qq1144
     have qq1146 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1143 qq1145
     let qq1148 := HeckeWeil.Money.scale 4 qq100
     have qq1149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq109) _ (HeckeWeil.Money.payLeaf 0 2 qq63)
     have qq1150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq84 + qq1148) _ qq1149
     have qq1151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq63) _ (HeckeWeil.Money.payLeaf 0 2 qq109)
     have qq1152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq84 + qq1148) _ qq1151
     let qq1154 := qq656 + qq1148
     let qq1155 := HeckeWeil.Money.scale 2 qq109
     let qq1156 := qq1155 + HeckeWeil.Money.scale 0 qq63
     have qq1157 := HeckeWeil.Money.payScale 1 2 (qq1154 + qq1156) (HeckeWeil.Money.scale 4 qq84 + qq1148 + qq1156) qq84 (@HeckeWeil.Money.payLeft 2 _ _ _ qq84 (@HeckeWeil.Money.payLeft 2 qq656 _ qq1148 qq84
       (@HeckeWeil.Money.payLeaf 2 2 qq84)))
     have qq1162 := fun (qq1139 : qq109 = qq109) (qq1140 : qq63 < qq109) (qq1141 : qq656 ≤ qq63) => have qq1147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq109 (@HeckeWeil.Money.payLeft 2 _ _ _ qq109
       (@HeckeWeil.Money.payLeaf 0 2 qq109))) qq1146 (HeckeWeil.Money.weakenEq _ _ qq1139) :); have qq1153 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1150 qq1152 qq1140 :); have qq1158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1157
       (@HeckeWeil.Money.payRight 1 qq1156 _ qq1154 qq63 (@HeckeWeil.Money.payRight 1 _ _ qq1155 qq63 (@HeckeWeil.Money.payLeaf 0 1 qq63))) qq1141 :); have qq1161 := (fun (qq1142 : qq657 < qq63) =>
       have qq1159 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq100 (@HeckeWeil.Money.payLeft 2 _ qq1154 _ qq100 (@HeckeWeil.Money.payRight 2 qq657 qq1148 qq656 qq100 (HeckeWeil.Money.payLeaf 2 2 qq100))))
       (@HeckeWeil.Money.payRight 1 _ _ _ qq63 (@HeckeWeil.Money.payRight 1 _ _ qq1155 qq63 (@HeckeWeil.Money.payLeaf 1 1 qq63))) qq1142 :); have qq1160 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq1147 qq1153)
       (HeckeWeil.Money.stepLT _ _ _ qq1158 qq1159) :); (HeckeWeil.Money.crash _ qq1160 :) :); (HeckeWeil.Money.refuteLt _ _ qq1161 :)
     have qq1163 := HeckeWeil.Money.protectCut _ qq1138 (HeckeWeil.Money.protectCut _ qq1162)
     have qq1187 := HeckeWeil.Money.payLeaf 6049792000000 18149376 qq92
     let qq1188 := HeckeWeil.Money.scale 6049792000000 qq77
     have qq1189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049822248960 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq1188 _ qq1187)
     have qq1190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394095968272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1189
     let qq1191 := HeckeWeil.Money.scale 6049792 qq96
     let qq1192 := HeckeWeil.Money.scale 6049792 qq95
     let qq1193 := HeckeWeil.Money.scale 6049792 qq88
     let qq1194 := HeckeWeil.Money.scale 6049792 qq89
     let qq1195 := HeckeWeil.Money.scale 6049792 qq86
     let qq1196 := qq1193 + (qq1194 + qq1195)
     let qq1197 := HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (qq1191 + qq1192) + qq1196
     let qq1198 := HeckeWeil.Money.scale 6049792 qq85
     let qq1199 := HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 6049792000000 qq79
     let qq1200 := HeckeWeil.Money.scale 6049792000000 qq81
     let qq1201 := qq1200 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)))
     let qq1202 := qq1198 + qq1199 + qq1201 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1203 := HeckeWeil.Money.payLeft _ _ _ qq1202 _ (HeckeWeil.Money.payLeft _ _ _ qq1197 _ qq1190)
     let qq1204 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394095968272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 6049822248960
       (Real.log 1) + (qq1188 + HeckeWeil.Money.scale 6049792000000 qq92))
     let qq1205 := HeckeWeil.Money.scale 6049810149376 qq92
     let qq1206 := HeckeWeil.Money.scale 6049822248960 (Real.log 1) + (qq1188 + qq1205)
     let qq1207 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394095968272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1206 + qq1197 + qq1202
     have qq1208 := HeckeWeil.Money.payScale 6049792 3 (qq1204 + qq1197 + qq1202) qq1207 qq92 qq1203
     have qq1209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 6049792 qq1191 _ qq1192 qq96
       (@HeckeWeil.Money.payLeaf 6049792 6049792 qq96))
     have qq1210 := HeckeWeil.Money.payRight _ _ _ qq1204 _ (HeckeWeil.Money.payLeft _ _ _ qq1196 _ qq1209)
     let qq1212 := HeckeWeil.Money.scale 12099584 qq96 + qq1192
     let qq1213 := HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1212
     have qq1214 := HeckeWeil.Money.payRight _ _ _ qq1213 _ (@HeckeWeil.Money.payRight 6049792 _ _ qq1193 qq89 (@HeckeWeil.Money.payLeft 6049792 qq193 qq1194 qq1195 qq89 (@HeckeWeil.Money.payLeaf 0 6049792 qq89)))
     have qq1215 := HeckeWeil.Money.payLeft _ _ _ qq1202 _ (HeckeWeil.Money.payRight _ _ _ qq1204 _ qq1214)
     have qq1216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049822248960 (Real.log 1)) _ (@HeckeWeil.Money.payRight 12099584 _ _ qq1188 qq92 (@HeckeWeil.Money.payLeaf 6049792000000 12099584 qq92))
     have qq1217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394095968272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1216
     let qq1218 := qq193 + qq1195
     let qq1219 := qq1193 + qq1218
     let qq1220 := qq1213 + qq1219
     have qq1221 := HeckeWeil.Money.payLeft _ _ _ qq1202 _ (HeckeWeil.Money.payLeft _ _ _ qq1220 _ qq1217)
     let qq1222 := qq1188 + HeckeWeil.Money.scale 6049804099584 qq92
     let qq1223 := HeckeWeil.Money.scale 6049822248960 (Real.log 1) + qq1222
     have qq1224 := HeckeWeil.Money.payScale 6049792 2 (qq1204 + qq1220 + qq1202) (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394095968272 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1223 + qq1220 + qq1202) qq92 qq1221
     have qq1226 := HeckeWeil.Money.payLeaf 0 6049822248960 (Real.log 1)
     have qq1227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394095968272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq1222 _ qq1226)
     have qq1228 := HeckeWeil.Money.payLeft _ _ _ qq1202 _ (HeckeWeil.Money.payLeft _ _ _ qq1220 _ qq1227)
     have qq1230 := HeckeWeil.Money.payLeft _ _ _ qq1201 _ (@HeckeWeil.Money.payRight 6049792 _ qq1199 qq1198 _ (@HeckeWeil.Money.payLeft 6049792 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6049792 _)))
     have qq1231 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1230
     let qq1232 := HeckeWeil.Money.scale 0 (Real.log 1) + qq1222
     let qq1233 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394095968272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1232 + qq1220
     let qq1234 := qq1198 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 6049792000000 qq79)
     have qq1235 := HeckeWeil.Money.payLeaf 6049792 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq1236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq1235
     have qq1237 := HeckeWeil.Money.payRight _ _ _ qq1234 _ (HeckeWeil.Money.payRight _ _ _ qq1200 _ qq1236)
     have qq1238 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1237
     let qq1239 := qq1234 + (qq1200 + (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))))
     let qq1240 := qq1239 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792
       (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1241 := qq1233 + qq1240
     have qq1242 := HeckeWeil.Money.payScale 6049792 1 (qq1233 + (qq1234 + qq1201 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) qq1241 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payRight _ _ _ qq1233 _ qq1238)
     have qq1243 := HeckeWeil.Money.payLeaf 6049792 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))
     have qq1244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq1243
     have qq1245 := HeckeWeil.Money.payRight _ _ _ qq1234 _ (HeckeWeil.Money.payRight _ _ _ qq1200 _ qq1244)
     have qq1246 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1245
     have qq1247 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1242 (HeckeWeil.Money.payRight _ _ _ qq1233 _ qq1246)
     have qq1249 := HeckeWeil.Money.payLeaf 6049792 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))
     have qq1250 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq1249
     have qq1251 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq1250
     have qq1252 := HeckeWeil.Money.payRight _ _ _ qq1233 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1251)
     let qq1253 := qq1239 + (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1254 := qq1233 + qq1253
     have qq1255 := HeckeWeil.Money.payScale 6049792 1 qq1241 qq1254 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) qq1252
     have qq1256 := HeckeWeil.Money.payLeaf 6049792 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
     have qq1257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ qq1256
     have qq1258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq1257
     have qq1259 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq1258
     have qq1260 := HeckeWeil.Money.payRight _ _ _ qq1233 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1259)
     have qq1261 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1255 qq1260
     have qq1265 := HeckeWeil.Money.payLeaf 42394095968272 127045632 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1) _ qq1265
     have qq1267 := HeckeWeil.Money.payLeft _ _ _ qq1220 _ (HeckeWeil.Money.payLeft _ _ _ qq1232 _ qq1266)
     have qq1268 := HeckeWeil.Money.payScale 6049792 21 qq1254 (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394223013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1232 + qq1220 + qq1253) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1253 _ qq1267)
     have qq1269 := HeckeWeil.Money.payLeft _ _ _ qq1222 _ (HeckeWeil.Money.payLeaf 0 6049792 (Real.log 1))
     have qq1270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394223013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1269
     have qq1271 := HeckeWeil.Money.payLeft _ _ _ qq1253 _ (HeckeWeil.Money.payLeft _ _ _ qq1220 _ qq1270)
     have qq1272 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1268 qq1271
     have qq1274 := HeckeWeil.Money.payLeaf 6049792 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))
     have qq1275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq1274
     have qq1276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq1275
     have qq1277 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq1276
     let qq1278 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394223013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 6049792 (Real.log 1) + qq1222) + qq1220
     have qq1279 := HeckeWeil.Money.payRight _ _ _ qq1278 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1277)
     have qq1280 := HeckeWeil.Money.payScale 6049792 1 (qq1278 + qq1240) (qq1278 + (qq1239 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 12099584 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) qq1279
     have qq1281 := HeckeWeil.Money.payLeaf 24199168 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq1282 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1281
     have qq1283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 12099584 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ qq1282
     have qq1284 := HeckeWeil.Money.payRight _ _ _ qq1278 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1283)
     have qq1285 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1280 qq1284
     have qq1287 := HeckeWeil.Money.payLeaf 30248960 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq1288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1287
     have qq1289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ qq1288
     have qq1290 := HeckeWeil.Money.payRight _ _ _ qq1278 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1289)
     have qq1291 := HeckeWeil.Money.payScale 6049792 3 (qq1278 + (qq1239 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 30248960 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
       (qq1278 + (qq1239 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792
       (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) qq1290
     have qq1292 := HeckeWeil.Money.payLeaf 12099711045632 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq1293 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1292
     have qq1294 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq1293
     have qq1295 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ qq1294
     have qq1296 := HeckeWeil.Money.payRight _ _ _ qq1278 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1295)
     have qq1297 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1291 qq1296
     have qq1300 := HeckeWeil.Money.payLeaf 24199168 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq1301 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12099717095424 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1300
     have qq1302 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ qq1301
     have qq1303 := HeckeWeil.Money.payRight _ _ _ qq1278 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1302)
     have qq1304 := HeckeWeil.Money.payLeaf 12099717095424 120995840 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq1305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1304
     have qq1306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq1305
     have qq1307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ qq1306
     have qq1308 := HeckeWeil.Money.payRight _ _ _ qq1278 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1307)
     let qq1309 := qq1239 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792
       (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099838091264 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1310 := HeckeWeil.Money.payScale 24199168 5 (qq1278 + (qq1239 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099717095424 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq1278 + qq1309)
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq1308
     have qq1311 := HeckeWeil.Money.payLeaf 6049792 24199168 (Real.log 1)
     have qq1312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394223013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq1222 _ qq1311)
     have qq1313 := HeckeWeil.Money.payLeft _ _ _ qq1309 _ (HeckeWeil.Money.payLeft _ _ _ qq1220 _ qq1312)
     have qq1314 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1310 qq1313
     let qq1316 := HeckeWeil.Money.scale 30248960 (Real.log 1) + qq1222
     let qq1317 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 42394223013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1316
     have qq1318 := HeckeWeil.Money.payRight _ _ _ qq1317 _ (@HeckeWeil.Money.payLeft 6049792000000 _ qq1213 qq1219 _ (@HeckeWeil.Money.payLeft 6049792000000 _ _ qq1212 _ (@HeckeWeil.Money.payLeaf 0 6049792000000 _)))
     have qq1319 := HeckeWeil.Money.payLeaf 12099838091264 12099584000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq1320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1319
     have qq1321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq1320
     have qq1322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ qq1321
     let qq1323 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1212 + qq1219
     let qq1324 := qq1317 + qq1323
     have qq1325 := HeckeWeil.Money.payRight _ _ _ qq1324 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1322)
     let qq1326 := qq1239 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792
       (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 24199422091264 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1327 := qq1324 + qq1326
     have qq1328 := HeckeWeil.Money.payScale 6049792000000 2 (qq1324 + qq1309) qq1327 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq1325
     have qq1329 := HeckeWeil.Money.payLeaf 6049792000000 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq1330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199422091264 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq1329
     have qq1331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq1330
     have qq1332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ qq1331
     have qq1333 := HeckeWeil.Money.payRight _ _ _ qq1324 _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1332)
     have qq1334 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1328 qq1333
     have qq1336 := HeckeWeil.Money.payLeaf 42394223013904 12099584000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1) _ qq1336
     have qq1338 := HeckeWeil.Money.payLeft _ _ _ qq1323 _ (HeckeWeil.Money.payLeft _ _ _ qq1316 _ qq1337)
     have qq1339 := HeckeWeil.Money.payScale 6049792000000 2 qq1327 (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1316 + qq1323 + qq1326) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1326 _ qq1338)
     have qq1340 := HeckeWeil.Money.payLeaf 30248960 6049792000000 (Real.log 1)
     have qq1341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq1222 _ qq1340)
     have qq1342 := HeckeWeil.Money.payLeft _ _ _ qq1326 _ (HeckeWeil.Money.payLeft _ _ _ qq1323 _ qq1341)
     have qq1343 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1339 qq1342
     let qq1347 := HeckeWeil.Money.scale 0 qq88 + qq1218
     have qq1348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 6049792 qq1191 _ qq1192 qq96 (@HeckeWeil.Money.payLeaf 6049792 6049792 qq96))
     let qq1349 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1223
     have qq1350 := HeckeWeil.Money.payRight _ _ _ qq1349 _ (HeckeWeil.Money.payLeft _ _ _ qq1347 _ qq1348)
     have qq1351 := HeckeWeil.Money.payLeft _ _ _ qq1218 _ (HeckeWeil.Money.payLeaf 0 6049792 qq88)
     have qq1352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1212) _ qq1351
     have qq1353 := HeckeWeil.Money.payLeft _ _ _ qq1326 _ (HeckeWeil.Money.payRight _ _ _ qq1349 _ qq1352)
     have qq1354 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1326 _ qq1350) qq1353
     have qq1355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 6049792 qq1192 _ qq1191 qq95 (@HeckeWeil.Money.payLeaf 6049792 6049792 qq95))
     have qq1356 := HeckeWeil.Money.payRight _ _ _ qq1349 _ (HeckeWeil.Money.payLeft _ _ _ qq1347 _ qq1355)
     have qq1358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049822248960 (Real.log 1)) _ (@HeckeWeil.Money.payRight 6049792000000 _ _ qq1188 qq92 (@HeckeWeil.Money.payLeaf 12099584 6049792000000 qq92))
     have qq1359 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1358
     let qq1360 := qq1191 + HeckeWeil.Money.scale 12099584 qq95
     have qq1361 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1360 + qq1347) _ qq1359
     let qq1362 := HeckeWeil.Money.scale 12099584 qq92
     have qq1363 := HeckeWeil.Money.payLeaf 0 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq1364 := HeckeWeil.Money.payLeft _ _ _ qq1347 _ (HeckeWeil.Money.payLeft _ _ _ qq1360 _ qq1363)
     have qq1365 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 6049822248960
       (Real.log 1) + (qq1188 + qq1362))) _ qq1364
     have qq1366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049822248960 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 6049792000000 qq1188 _ qq1362 qq77 (@HeckeWeil.Money.payLeaf 6049792000000 6049792000000 qq77))
     have qq1367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1366
     let qq1368 := HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1360
     let qq1369 := qq1368 + qq1347
     have qq1370 := HeckeWeil.Money.payLeft _ _ _ qq1326 _ (HeckeWeil.Money.payLeft _ _ _ qq1369 _ qq1367)
     have qq1371 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1326 _ qq1365) qq1370
     have qq1373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _
       (HeckeWeil.Money.payLeaf 0 6049792000000 qq81)
     have qq1374 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 24199422091264 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payRight _ _ _ qq1234 _ qq1373)
     let qq1375 := HeckeWeil.Money.scale 12099584000000 qq77
     let qq1376 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 6049822248960 (Real.log 1) + (qq1375 + qq1362)) + qq1369
     let qq1377 := qq394 + (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)))
     let qq1378 := qq1234 + qq1377 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 24199422091264 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1379 := qq1376 + qq1378
     have qq1380 := HeckeWeil.Money.payScale 6049792 1000000 qq1379 (qq1376 + qq1326) qq81 (HeckeWeil.Money.payRight _ _ _ qq1376 _ qq1374)
     have qq1381 := HeckeWeil.Money.payLeaf 12099584 6049798049792 qq92
     have qq1382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049822248960 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq1375 _ qq1381)
     have qq1383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1382
     have qq1384 := HeckeWeil.Money.payLeft _ _ _ qq1378 _ (HeckeWeil.Money.payLeft _ _ _ qq1369 _ qq1383)
     let qq1385 := HeckeWeil.Money.scale 6049822248960 (Real.log 1) + (qq1375 + qq1205)
     let qq1386 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 54493807013904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1385
     have qq1387 := HeckeWeil.Money.payScale 6049792 1000001 qq1379 (qq1386 + qq1369 + qq1378) qq92 qq1384
     have qq1390 := HeckeWeil.Money.payRight _ _ _ qq193 _ (HeckeWeil.Money.payLeaf 0 6049792 qq86)
     have qq1391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq88) _ qq1390
     have qq1392 := HeckeWeil.Money.payRight _ _ _ qq1386 _ (HeckeWeil.Money.payRight _ _ _ qq1368 _ qq1391)
     have qq1393 := HeckeWeil.Money.payLeft _ _ _ (qq193 + qq415) _ (HeckeWeil.Money.payLeaf 0 6049792 qq88)
     have qq1394 := HeckeWeil.Money.payRight _ _ _ qq1386 _ (HeckeWeil.Money.payRight _ _ _ qq1368 _ qq1393)
     have qq1395 := HeckeWeil.Money.payRight _ _ _ qq1368 _ (@HeckeWeil.Money.payRight 6049792 _ _ qq1193 qq89 (@HeckeWeil.Money.payLeft 6049792 qq193 qq1194 qq415 qq89 (@HeckeWeil.Money.payLeaf 0 6049792 qq89)))
     have qq1396 := HeckeWeil.Money.payLeft _ _ _ qq1378 _ (HeckeWeil.Money.payRight _ _ _ qq1386 _ qq1395)
     have qq1397 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1378 _ qq1394) qq1396
     have qq1399 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 24199422091264 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payLeft 6049792 _ qq1234 qq1377 qq85 (@HeckeWeil.Money.payLeft 6049792 qq430 qq1198 _ qq85 (@HeckeWeil.Money.payLeaf 0 6049792 qq85)))
     let qq1400 := qq1386 + (qq1368 + (qq1193 + (qq1194 + qq415)))
     have qq1401 := HeckeWeil.Money.payLeft _ _ _ qq1377 _ (@HeckeWeil.Money.payRight 6049792 _ qq1199 qq430 _ (@HeckeWeil.Money.payLeft 6049792 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6049792 _)))
     have qq1402 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 24199422091264 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1401
     have qq1403 := HeckeWeil.Money.payRight _ _ _ qq1386 _ (@HeckeWeil.Money.payRight 6049792 _ qq1196 qq1368 qq86 (@HeckeWeil.Money.payRight 6049792 _ _ qq1193 qq86 (@HeckeWeil.Money.payRight 6049792 qq415 qq1195 qq1194 qq86
       (HeckeWeil.Money.payLeaf 0 6049792 qq86))))
     let qq1404 := qq430 + qq1199
     let qq1405 := qq1404 + qq1377
     let qq1406 := qq1405 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792
       (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 24199422091264 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1407 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1400 _ qq1402) (HeckeWeil.Money.payLeft _ _ _ qq1406 _ qq1403)
     have qq1409 := HeckeWeil.Money.payLeaf 12099711045632 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq1410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1409
     have qq1411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq1410
     have qq1412 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ qq1411
     let qq1413 := qq1368 + qq1196
     let qq1414 := qq1386 + qq1413
     have qq1415 := HeckeWeil.Money.payRight _ _ _ qq1414 _ (HeckeWeil.Money.payRight _ _ _ qq1405 _ qq1412)
     let qq1416 := qq1405 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792
       (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1417 := qq1414 + qq1416
     have qq1418 := HeckeWeil.Money.payScale 2954031017 4096 qq1417 (qq1414 + qq1406) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq1415
     have qq1419 := HeckeWeil.Money.payLeaf 54493807013904 28095789002687 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1) _ qq1419
     have qq1421 := HeckeWeil.Money.payLeft _ _ _ qq1413 _ (HeckeWeil.Money.payLeft _ _ _ qq1385 _ qq1420)
     let qq1422 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 82589596016591 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1385 + qq1413
     let qq1423 := qq1422 + qq1416
     have qq1424 := HeckeWeil.Money.payScale 2954031017 9511 qq1417 qq1423 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1416 _ qq1421)
     have qq1427 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payRight 6049792 _ qq1377 qq1404 _ (@HeckeWeil.Money.payRight 6049792 _ _ qq394 _ qq1236))
     let qq1428 := qq394 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)))
     let qq1429 := qq1404 + qq1428 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1430 := qq1422 + qq1429
     have qq1431 := HeckeWeil.Money.payScale 1477 4096 qq1430 qq1423 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payRight _ _ _ qq1422 _ qq1427)
     have qq1432 := HeckeWeil.Money.payLeaf 82589596016591 9590161 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1433 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1) _ qq1432
     have qq1434 := HeckeWeil.Money.payLeft _ _ _ qq1413 _ (HeckeWeil.Money.payLeft _ _ _ qq1385 _ qq1433)
     let qq1435 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 82589605606752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1385 + qq1413
     have qq1436 := HeckeWeil.Money.payScale 1477 6493 qq1430 (qq1435 + qq1429) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1429 _ qq1434)
     have qq1438 := HeckeWeil.Money.payLeft _ _ _ qq1428 _ (@HeckeWeil.Money.payRight 6049792000000 _ qq1199 qq430 qq79 (@HeckeWeil.Money.payRight 6049792000000 qq512 _ _ qq79 (@HeckeWeil.Money.payLeaf 0 6049792000000 qq79)))
     have qq1439 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1438
     have qq1440 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _
       (HeckeWeil.Money.payLeaf 0 6049792000000 qq81)
     have qq1441 := HeckeWeil.Money.payRight _ _ _ (qq430 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + qq512)) _ qq1440
     have qq1442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1441
     have qq1444 := HeckeWeil.Money.payLeaf 46290853606752 36298752000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1445 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1) _ qq1444
     have qq1446 := HeckeWeil.Money.payLeft _ _ _ qq1413 _ (HeckeWeil.Money.payLeft _ _ _ qq1206 _ qq1445)
     let qq1447 := qq430 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + qq512) + qq1201 + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1448 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 46290853606752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1206
     let qq1449 := qq1448 + qq1413
     have qq1450 := HeckeWeil.Money.payScale 6049792000000 6 (qq1449 + qq1447) (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 82589605606752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1206 + qq1413 + qq1447) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1447 _ qq1446)
     have qq1451 := HeckeWeil.Money.payLeaf 6049792000000 6049792000000 qq77
     have qq1452 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049822248960 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq1205 _ qq1451)
     have qq1453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 82589605606752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1452
     have qq1454 := HeckeWeil.Money.payLeft _ _ _ qq1447 _ (HeckeWeil.Money.payLeft _ _ _ qq1413 _ qq1453)
     have qq1455 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1450 qq1454
     have qq1456 := HeckeWeil.Money.payLeft _ _ _ qq1201 _ (@HeckeWeil.Money.payRight 6049792000000 _ qq1199 qq430 qq79 (@HeckeWeil.Money.payRight 6049792000000 qq512 _ _ qq79 (@HeckeWeil.Money.payLeaf 0 6049792000000 qq79)))
     have qq1457 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1456
     have qq1460 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 6049792 qq1192 _ qq1191 qq95
       (@HeckeWeil.Money.payLeaf 6049792 6049792 qq95))
     have qq1461 := HeckeWeil.Money.payRight _ _ _ qq1448 _ (HeckeWeil.Money.payLeft _ _ _ qq1196 _ qq1460)
     let qq1462 := qq1404 + qq1201 + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1463 := HeckeWeil.Money.payLeaf 46290853606752 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1) _ qq1463
     have qq1465 := HeckeWeil.Money.payLeft _ _ _ qq1197 _ (HeckeWeil.Money.payLeft _ _ _ qq1206 _ qq1464)
     let qq1466 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 46290859656544 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1206 + qq1197
     have qq1467 := HeckeWeil.Money.payScale 6049792 1 (qq1448 + qq1197 + qq1462) (qq1466 + qq1462) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1462 _ qq1465)
     have qq1468 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) + (HeckeWeil.Money.scale 24199168 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 12099711045632 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payLeft 6049792 qq1404 _ qq1201 qq85 (@HeckeWeil.Money.payLeft 6049792 qq430 qq1198 qq1199 qq85 (@HeckeWeil.Money.payLeaf 0 6049792 qq85)))
     have qq1469 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1467 (HeckeWeil.Money.payRight _ _ _ qq1466 _ qq1468)
     have qq1471 := HeckeWeil.Money.payLeaf 40195515688272 6095343968272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1472 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1) _ qq1471
     have qq1473 := HeckeWeil.Money.payLeft _ _ _ qq1197 _ (HeckeWeil.Money.payLeft _ _ _ qq1206 _ qq1472)
     let qq1474 := HeckeWeil.Money.scale 1523835992068 1 + HeckeWeil.Money.scale 40195515688272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq1206 + qq1197 + qq1202
     have qq1475 := HeckeWeil.Money.payScale 1523835992068 4 qq1474 (qq1466 + qq1202) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1202 _ qq1473)
     have qq1476 := HeckeWeil.Money.payLeaf 1523835992068 1523835992068 1
     have qq1477 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40195515688272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1476
     have qq1478 := HeckeWeil.Money.payLeft _ _ _ qq1197 _ (HeckeWeil.Money.payLeft _ _ _ qq1206 _ qq1477)
     have qq1480 := HeckeWeil.Money.payLeaf 40195515688272 2198580280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1481 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523835992068 1) _ qq1480
     have qq1482 := HeckeWeil.Money.payLeft _ _ _ qq1197 _ (HeckeWeil.Money.payLeft _ _ _ qq1206 _ qq1481)
     have qq1483 := HeckeWeil.Money.payScale 219858028 10000 qq1474 qq1207 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1202 _ qq1482)
     have qq1489 := fun (qq1164 : qq96 = qq112) (qq1165 : qq89 = qq111) (qq1166 : Real.log 1 = 0) (qq1167 : Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) (qq1168 : Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) (qq1169 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq1170 : Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) (qq1171 : Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
       (qq1172 : Real.log (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1) (qq1173 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (qq1174 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
       (qq1175 : qq95 = qq97) (qq1176 : qq92 = qq94) (qq1177 : qq91 = qq93) (qq1178 : qq86 = qq90) (qq1179 : qq85 = qq87) (qq1180 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq1181 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq1182 : qq79 ≤ qq81)
       (qq1183 : qq78 < qq79) (qq1184 : qq95 < qq113) (qq1185 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have qq1211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1208
       (HeckeWeil.Money.payLeft _ _ _ qq1202 _ qq1210) (HeckeWeil.Money.flipEq _ _ qq1164) :); have qq1225 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1215 qq1224 (HeckeWeil.Money.weakenEq _ _ qq1165) :);
       have qq1229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1228 (@HeckeWeil.Money.payZero 6049822248960 _) (HeckeWeil.Money.weakenEq _ _ qq1166) :); have qq1248 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq1233 _ qq1231) qq1247 (@HeckeWeil.Money.weakenEq _ _ qq1167) :); have qq1262 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1233 _ qq1246) qq1261
       (@HeckeWeil.Money.weakenEq _ _ qq1168) :); have qq1263 := (HeckeWeil.Money.stepLL _ _ _ qq1229 (HeckeWeil.Money.stepLL _ _ _ qq1248 qq1262) :); have qq1264 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq1211 qq1225) qq1263 :); have qq1273 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1260 qq1272 (@HeckeWeil.Money.weakenEq _ _ qq1169) :); have qq1286 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 6049792 qq1240 qq1253 _ _ (HeckeWeil.Money.payRight _ _ _ qq1239 _ qq1251)) qq1285 (@HeckeWeil.Money.weakenEq _ _ qq1170) :); have qq1298 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 6049792 _ _ qq1278 _ (@HeckeWeil.Money.payRight 6049792 _ _ qq1239 _ (@HeckeWeil.Money.payLeft 6049792 _ _ _ _ qq1276))) qq1297 (@HeckeWeil.Money.weakenEq _ _ qq1171) :);
       have qq1299 := (HeckeWeil.Money.stepLL _ _ _ qq1273 (HeckeWeil.Money.stepLL _ _ _ qq1286 qq1298) :); have qq1315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1303 qq1314 (@HeckeWeil.Money.weakenEq _ _ qq1172) :);
       have qq1335 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1309 _ qq1318) qq1334 (@HeckeWeil.Money.weakenEq _ _ qq1173) :); have qq1344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1333 qq1343
       (@HeckeWeil.Money.weakenEq _ _ qq1174) :); have qq1345 := (HeckeWeil.Money.stepLL _ _ _ qq1315 (HeckeWeil.Money.stepLL _ _ _ qq1335 qq1344) :); have qq1346 := (HeckeWeil.Money.stepLL _ _ _ qq1264
       (HeckeWeil.Money.stepLL _ _ _ qq1299 qq1345) :); have qq1357 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1354 (HeckeWeil.Money.payLeft _ _ _ qq1326 _ qq1356) (HeckeWeil.Money.flipEq _ _ qq1175) :);
       have qq1372 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1326 _ qq1361) qq1371 (HeckeWeil.Money.weakenEq _ _ qq1176) :); have qq1388 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1380 qq1387
       (HeckeWeil.Money.weakenEq _ _ qq1177) :); have qq1389 := (HeckeWeil.Money.stepLL _ _ _ qq1357 (HeckeWeil.Money.stepLL _ _ _ qq1372 qq1388) :); have qq1398 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq1378 _ qq1392) qq1397 (HeckeWeil.Money.weakenEq _ _ qq1178) :); have qq1408 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1400 _ qq1399) qq1407
       (HeckeWeil.Money.weakenEq _ _ qq1179) :); have qq1425 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1418 qq1424 qq1180 :); have qq1426 := (HeckeWeil.Money.stepLL _ _ _ qq1398 (HeckeWeil.Money.stepLL _ _ _ qq1408 qq1425) :);
       have qq1437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1431 qq1436 qq1181 :); have qq1443 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1435 _ qq1439) (HeckeWeil.Money.payRight _ _ _ qq1435 _ qq1442) qq1182 :);
       have qq1458 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1455 (HeckeWeil.Money.payRight _ _ _ qq1449 _ qq1457) qq1183 :); have qq1459 := (HeckeWeil.Money.stepLT _ _ _ qq1437 (HeckeWeil.Money.stepLT _ _ _ qq1443 qq1458) :);
       have qq1470 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1462 _ qq1461) qq1469 qq1184 :); have qq1484 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 219858028 6931 qq1474 _ _
       (HeckeWeil.Money.payLeft _ _ _ qq1202 _ qq1478)) qq1483 qq1185 :); have qq1488 := (fun (qq1186 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq1479 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1475
       (HeckeWeil.Money.payLeft _ _ _ qq1202 _ qq1478) qq1186 :); have qq1485 := (HeckeWeil.Money.stepTT _ _ _ qq1470 (HeckeWeil.Money.stepTT _ _ _ qq1479 qq1484) :); have qq1486 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq1389 qq1426) (HeckeWeil.Money.stepTT _ _ _ qq1459 qq1485) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq1346 qq1486) :) :); (HeckeWeil.Money.refuteLt _ _ qq1488 :)
     have qq1490 := HeckeWeil.Money.stepTL _ _ _ qq43 (HeckeWeil.Money.flipEq _ _ qq46)
     have qq1491 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ qq6 qq6 _ _ (HeckeWeil.Money.NormLemma.rr qq6) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq6 99))
     have qq1492 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq1491 (HeckeWeil.Money.NormLemma.rr (P u))
     have qq1493 := HeckeWeil.Money.Translate.yes _ _ qq1492 (@And.left _ _ (@P_bounds u))
     have qq1494 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq1490) qq1493
     have qq1495 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq98) (HeckeWeil.Money.DB.evenPos _ 4000 qq1494)
     have qq1496 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2000 qq1494) (scale_pos q)
     have qq1497 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 5 0 qq99) (HeckeWeil.Money.DB.mulPP _ _ qq1495 qq1496)
     have qq1498 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq1490) qq1493
     have qq1499 := HeckeWeil.Money.DB.logPosLe _ _ qq1490 (HeckeWeil.Money.weakenEq _ _ qq46)
     have qq1500 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
     have qq1501 := HeckeWeil.Money.LogConst.powBound 1 2 6492 4096 rfl
     have qq1502 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
     have qq1503 := HeckeWeil.Money.LogConst.splitLog 152587890624 3124 3 4 rfl
     have qq1504 := HeckeWeil.Money.LogConst.splitLog 476837158203124 152587890624 1 3124 rfl
     have qq1505 := HeckeWeil.Money.LogConst.splitLog 2097151 1 21 0 rfl
     have qq1506 := HeckeWeil.Money.LogConst.splitLog 999999999999999999999 476837158203124 1 2097151 rfl
     have qq1507 := HeckeWeil.Money.LogConst.splitLog 2999999999999999999999 2 1 999999999999999999999 rfl
     have qq1508 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
     have qq1509 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
     have qq1510 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
     have qq1511 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
     have qq1512 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1509 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1510 qq1511)
     have qq1513 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) qq1512
     have qq1514 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1513) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
     have qq1515 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) qq1514
     have qq1516 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
     have qq1517 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1508 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1515 qq1516)
     have qq1518 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) qq1517
     have qq1519 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq51 (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ _ (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq7 _)) qq1518
     have qq1520 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr qq74) qq1519
     have qq1521 := HeckeWeil.Money.Translate.yes _ _ qq1520 (@And.right _ _ (@P_bounds u))
     have qq1522 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq51 (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ _ (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq7 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have qq1523 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1522 (HeckeWeil.Money.NormLemma.rpnat qq51 1)
     have qq1524 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq7 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) qq1523
     have qq1525 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 5) qq1524
     have qq1526 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have qq1527 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
     have qq1528 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
     have qq1529 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1526 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1527 qq1528)
     have qq1530 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq1529
     have qq1531 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq1530
     have qq1532 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
     have qq1533 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1531 qq1532)
     have qq1534 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) qq1533
     have qq1535 := HeckeWeil.Money.NormLemma.qp_mul 4 0 99999999999999999999 0 499999999999999999999 0 rfl
     have qq1536 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq1534 qq1535) (HeckeWeil.Money.NormLemma.rr qq4)
     have qq1537 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1525 qq1536
     have qq1538 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq82 _)
       (@HeckeWeil.Money.NormLemma.tiass _ qq4 qq82))) (@HeckeWeil.Money.NormLemma.tr _ _ qq84 (@HeckeWeil.Money.NormLemma.tiass' _ _ qq83) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq83 qq83
       (@HeckeWeil.Money.NormLemma.qp_mul 5 0 499999999999999999999 0 2999999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr qq83)))
     have qq1539 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq82 _) qq1538
     have qq1540 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have qq1541 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1540 (HeckeWeil.Money.NormLemma.rpnat (P u) 1999)
     have qq1542 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) A) qq1541
     have qq1543 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 5) qq1542
     have qq1544 := HeckeWeil.Money.Translate.rdiv qq4 (P u ^ (2 * A) :)
     have qq1545 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have qq1546 := HeckeWeil.Money.NormLemma.qp_mul 1 0 1999 0 3999 0 rfl
     have qq1547 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1545 qq1546)
     have qq1548 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) qq1547
     have qq1549 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1548 (HeckeWeil.Money.NormLemma.rpnat (P u) 3999)
     have qq1550 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (2 * A)) qq1549
     have qq1551 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1550)
     have qq1552 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1551 (HeckeWeil.Money.NormLemma.ticomm qq4 (qq98⁻¹))
     have qq1553 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1543 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1544 qq1552)
     have qq1554 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 5 0)
     have qq1555 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ qq99 (@HeckeWeil.Money.NormLemma.tiass _ qq4 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)))
     have qq1556 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1554 qq1555
     have qq1557 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) qq1556
     have qq1558 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq1537 qq1539) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1553 qq1557)
     have qq1559 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq51 (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ _ (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq7 _)) (HeckeWeil.Money.NormLemma.qp_nat 2)
     have qq1560 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1559 (HeckeWeil.Money.NormLemma.rpnat qq51 2)
     have qq1561 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq7 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3) qq1560
     have qq1562 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq1561
     have qq1563 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1562 (HeckeWeil.Money.NormLemma.ticomm qq4 qq57)
     have qq1564 := HeckeWeil.Money.Translate.r_le qq5 _ _ _ qq1558 qq1563
     have qq1566 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq1570 := fun (qq1 : (¬qq5 ≤ qq4 * L u ^ 3 :)) => have qq1565 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq1564 qq1) :); have qq1567 := (HeckeWeil.Money.protectCut _ qq575
       (HeckeWeil.Money.protectCut _ qq600) (HeckeWeil.Money.protectCut _ qq631) (HeckeWeil.Money.protectCut _ qq654) qq1163 (HeckeWeil.Money.protectCut _ qq1489) qq48 (HeckeWeil.Money.DB.mulLogP _ _ qq1497) (@HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.DB.mulPP _ _ qq1495 qq1496)) (HeckeWeil.Money.DB.mulLogP _ _ qq1496) qq1498 qq1499 (HeckeWeil.Money.DB.rpLog _ _ _ qq41 qq42) (HeckeWeil.Money.relax _ _ (scale_pos q)) (@HeckeWeil.Money.DB.logPosLe _ qq23
       (@Real.exp_pos _) qq25) qq1500 qq1501 qq1502 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl) (HeckeWeil.Money.LogConst.splitLog 3124 4 5 0 rfl) qq1503 qq1504 qq1505 qq1506 qq1507
       (HeckeWeil.Money.LogConst.splitLog 5 1 1 2 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq1521 (scale_pos q) qq1565 (@Real.log_exp _) qq1566 (HeckeWeil.Money.DB.powLog qq6 100)
       (HeckeWeil.Money.NormLemma.rr qq109) (HeckeWeil.Money.DB.powLog (P u) 2000) (Real.log_inv qq98) (HeckeWeil.Money.DB.powLog (P u) 4000) (HeckeWeil.Money.DB.powLog qq51 2) (HeckeWeil.Money.DB.powLog qq51 3)
       (HeckeWeil.Money.DB.mulScale 99 0 qq7) HeckeWeil.Money.DB.onePos :); have qq1568 := (HeckeWeil.Money.protectCut _ qq68 qq1567 (scale_pos q) :); have qq1569 := (HeckeWeil.Money.protectCut _ qq55
       (HeckeWeil.Money.protectCut _ qq61 qq1568) :); (HeckeWeil.Money.badPair _ _ qq49 qq1569 :)
     exact byContradiction qq1570)

end Activation
end OAI.NumberTheory.ShaFiniteness
