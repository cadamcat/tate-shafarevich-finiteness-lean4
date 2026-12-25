-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt
public import OAI.NumberTheory.ShaFiniteness.Slots
public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI
public import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Summing ramification errors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC Param Filter
open scoped BigOperators

namespace Script

variable (D : Script)

abbrev patch (I : Finset Nat.Primes) : Finset (FinPlace D.K) :=
  I.sigma (fun _ => Finset.univ)

lemma patch_sum (I : Finset Nat.Primes) (f : FinPlace D.K → ℝ) :
    ∑ v ∈ D.patch I, D.wt v * f v = ∑ q ∈ I, 𝔼 v : FinEmb D.K q, f ⟨q,v⟩ := by
  unfold patch wt
  rw [Finset.sum_sigma]
  simp only [← Finset.mul_sum, Finset.expect_eq_sum_div_card, Finset.card_univ,
    D.card_finEmb, div_eq_inv_mul]

lemma patch_adequate {p : FinPlace D.K → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∃ I : Finset Nat.Primes, ∀ v ∉ D.patch I, p v := by
  classical
  refine ⟨(mem_cofinite.mp h).toFinset.image Sigma.fst, ?_⟩
  intro v
  contrapose!
  intro hv
  exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ (by simpa), Finset.mem_univ _⟩

end Script

namespace Activation
open Classical

variable {E : Geo} {u : Param} {D : ActData E u}
variable {M : Type} (q : ℚ) (S : Switch D.arena M)


def fringe (u : Param) (q : ℚ) := scale q / u.P ^ (2*A)

def interest (v : FinPlace D.K) :=
  6 * diffLog D.K v.1 *
    (if v.1 ∈ D.arena.exc then 5*C0 * scale q
     else if D.arena.Hot v.1 ∧ S.Involved v.2 then fringe u q else 0)

lemma interest_exc {v} (h : v.1 ∈ D.arena.exc) :
    interest q S v = 6 * diffLog D.K v.1 * (5*C0 * scale q) := by
  rw [interest, if_pos h]

lemma interest_unram {v} (h : Unram D.K v.1) :
    interest q S v = 0 := by
  rw [interest, h.diffLog_eq, mul_zero, zero_mul]

lemma interest_hot {v} (h : D.arena.Hot v.1) :
    interest q S v = 6 * diffLog D.K v.1 * (if S.Involved v.2 then fringe u q else 0) := by
  simp [interest, h.1, h]

def interestA (D : ActData E u) (r) := if r ∈ D.arena.exc then diffLog D.K r else 0

def interestB (r) := if D.arena.Hot r then
    diffLog D.K r * 𝔼 v : FinEmb D.K r, (if S.Involved v then (1 : ℝ) else 0)
  else 0

lemma expect_interest (r) :
    (𝔼 v : FinEmb D.K r, interest q S ⟨r,v⟩) =
      6 * interestA D r * (5*C0 * scale q) + 6 * interestB S r * fringe u q := by
  by_cases h : D.arena.Hot r
  · simp only [interest, interestA, interestB, if_neg h.1, h, true_and, if_true,
      mul_zero, zero_mul, zero_add]
    rw [← mul_assoc, Finset.mul_expect, Finset.expect_mul]
    exact Finset.expect_congr rfl fun _ _ => by split <;> ring
  · simp [interest, interestA, interestB, h]

lemma interest_sum (I : Finset Nat.Primes) :
    ∑ v ∈ D.script.patch I, D.script.wt v * interest q S v ≤ scale q * u.L ^ 3 := by
  have ha : ∑ r ∈ I, interestA D r ≤ u.L ^ 2 := by
    unfold interestA
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => diffLog_nonneg ..)).trans D.arena.exc_cost
  have hb : ∑ r ∈ I, interestB S r ≤ u.P ^ A := by
    unfold interestB
    rw [← Finset.sum_filter]
    refine le_of_eq_of_le ?_ (S.light (I.filter D.arena.Hot) (fun _ h => (Finset.mem_filter.mp h).2))
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg ((diffLog D.K r) * ·) (Finset.expect_congr rfl fun v _ => ?_)
    by_cases h : S.Involved v
    · exact (if_pos h).trans (if_pos (show ∃ i σ τ, _ from h)).symm
    · exact (if_neg h).trans (if_neg (show ¬∃ i σ τ, _ from h)).symm
  rw [D.script.patch_sum]
  simp_rw [expect_interest, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  refine le_trans (b := 6 * u.L ^ 2 * (5*C0 * scale q) + 6 * u.P ^ A * fringe u q) ?_ ?_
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
                   let qq3 : ℝ := Nat.cast (r u) ^ 100
                   let qq4 := (qq3 ^ 4000)⁻¹
                   let qq5 := scale q
                   have qq10 := fun (qq2 : qq4 * qq5 < 0) (qq6 : 0 ≤ qq4) => have qq9 := (fun (qq7 : 0 ≤ qq5) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq6 qq7) qq2 :); (HeckeWeil.Money.refuteLe _ _ qq9 :)
                   have qq11 := HeckeWeil.Money.Translate.rdiv qq5 (P u ^ (2 * A) :)
                   have qq12 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) (HeckeWeil.Money.NormLemma.qp_nat 99)
                   have qq13 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (r u)) 99
                   have qq14 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                     (HeckeWeil.Money.NormLemma.tr _ _ _ qq12 qq13)
                   have qq15 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                   have qq16 := HeckeWeil.Money.NormLemma.qp_mul 1 0 1999 0 3999 0 rfl
                   have qq17 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq15 qq16)
                   have qq18 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq14 qq17
                   have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ qq18 (HeckeWeil.Money.NormLemma.rpnat qq3 3999)
                   have qq20 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2) * A)) :) _ (HeckeWeil.Money.Translate.rpowN (P u) (2 * A)) qq19
                   have qq21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq20)
                   have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ qq21 (HeckeWeil.Money.NormLemma.ticomm qq5 qq4)
                   have qq23 := HeckeWeil.Money.Translate.r_le _ (fringe u q) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ qq11 qq22)
                   have qq25 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (qq3 ^ 4000 :)) (HeckeWeil.Money.DB.evenNN qq3 2000)
                   have qq27 := fun (qq1 : ¬0 ≤ fringe u q) => have qq24 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq23 qq1) :);
                     (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ qq10 qq24 qq25) (HeckeWeil.Money.relax _ _ (scale_pos q)) :)
                   exact byContradiction qq27))
  · (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
     let qq4 := scale q
     let qq5 := 6 * L u ^ 2 * (5 * C0 * qq4) + 6 * P u ^ A * fringe u q
     let qq6 : ℝ := Nat.cast u.t
     let qq7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq6
     let qq8 : ℝ := Nat.cast (r u)
     let qq9 := Real.log qq8
     have qq10 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq16 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq20 := fun (qq11 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq12 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq14 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq11 :);
       have qq15 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq12 :); have qq19 := (fun (qq13 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have qq17 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq16 qq13 :);
       have qq18 := (HeckeWeil.Money.stepTT _ _ _ qq14 (HeckeWeil.Money.stepTT _ _ _ qq15 qq17) :); (HeckeWeil.Money.crash _ qq18 :) :); (HeckeWeil.Money.refuteLt _ _ qq19 :)
     have qq21 := HeckeWeil.Money.protectCut _ qq20 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq22 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq10 2) HeckeWeil.Money.DB.onePos qq21
     have qq23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq24 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq24
     have qq26 := HeckeWeil.Money.NormLemma.tr _ _ _ qq25 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq27 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq26
     have qq28 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq27) (HeckeWeil.Money.NormLemma.rr qq6)
     have qq29 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ qq28 (t_big u))
     let qq31 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq6)
     have qq34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq31) _ (HeckeWeil.Money.payLeaf 0 1 qq7)
     have qq35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq9) _ qq34
     have qq36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq7) _ (HeckeWeil.Money.payLeaf 1 1 qq31)
     have qq37 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq9) _ qq36
     have qq42 := fun (qq30 : qq31 = qq7) (qq32 : qq31 ≤ qq9) => have qq38 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq35 qq37 (HeckeWeil.Money.flipEq _ _ qq30) :); have qq41 := (fun (qq33 : qq9 < qq7) =>
       have qq39 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq31 qq9 qq37 (@HeckeWeil.Money.payLeft 1 _ _ _ qq9 (@HeckeWeil.Money.payLeaf 1 1 qq9)) qq32) (@HeckeWeil.Money.payLt 0 _ _ _ qq9 qq7
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq9 (@HeckeWeil.Money.payLeaf 1 1 qq9)) qq35 qq33) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq38 qq39) :) :); (HeckeWeil.Money.refuteLt _ _ qq41 :)
     have qq43 := HeckeWeil.Money.NormLemma.ticomm qq6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq44 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq45 := HeckeWeil.Money.DB.rpPos _ qq6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq46 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq6)
     have qq47 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq46
     have qq48 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq47
     have qq49 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq8) qq48
     have qq50 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq49 (r_eq u))
     have qq51 := HeckeWeil.Money.protectCut _ qq42 (HeckeWeil.Money.DB.rpLog _ _ _ qq43 qq44) (HeckeWeil.Money.DB.logPosLe _ _ qq45 qq50)
     have qq52 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq7) _ _ _ (HeckeWeil.Money.Bridge.right qq9) (HeckeWeil.Money.DB.mulPP _ _ qq22 qq29) qq51
     let qq54 := HeckeWeil.Money.NormLemma.qp 99 0 * qq9
     have qq58 := fun (qq53 : qq54 ≤ 0) => have qq57 := (fun (qq55 : 0 < qq9) => have qq56 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq9) qq55 :); (HeckeWeil.Money.absurdLt _ _ qq56 qq53 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq57 :)
     let qq60 := qq54 ^ 3
     have qq64 := fun (qq59 : qq60 ≤ 0) => have qq63 := (fun (qq61 : 0 < qq54) => have qq62 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq54 1) qq61 :); (HeckeWeil.Money.absurdLt _ _ qq62 qq59 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq63 :)
     let qq66 := qq60 * qq4
     have qq71 := fun (qq65 : qq66 ≤ 0) (qq67 : 0 < qq4) => have qq70 := (fun (qq68 : 0 < qq60) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq68 qq67) qq65 :); (HeckeWeil.Money.refuteLt _ _ qq70 :)
     let qq73 := HeckeWeil.Money.scale 1 qq54
     let qq74 := HeckeWeil.Money.scale 100 qq9
     let qq76 := qq54 ^ 2
     let qq77 := qq4 * qq76
     let qq78 := HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0 * qq77
     let qq79 := Real.log qq78
     let qq80 := Real.log qq77
     let qq81 := Real.log qq4
     let qq82 := Real.log qq76
     let qq83 := Real.log qq66
     let qq84 := Real.log qq60
     let qq85 := qq8 ^ 100
     let qq86 := qq85 ^ 4000
     let qq87 := qq86⁻¹
     let qq88 := qq85 ^ 2000 * qq4
     let qq89 := qq87 * qq88
     let qq90 := HeckeWeil.Money.NormLemma.qp 5 0 * qq89
     let qq91 := Real.log qq90
     let qq92 := Real.log qq89
     let qq93 := Real.log (HeckeWeil.Money.NormLemma.qp 5 0) + qq92
     let qq94 := Real.log qq87
     let qq95 := Real.log qq88
     let qq96 := qq94 + qq95
     let qq97 := Real.log (qq85 ^ 2000)
     let qq98 := qq97 + qq81
     let qq99 := qq78 + qq90
     let qq100 := Real.log qq85
     let qq101 := Real.log qq86
     let qq102 := Real.log qq54
     let qq103 := HeckeWeil.Money.scale 2 qq102
     let qq104 := HeckeWeil.Money.scale 3 qq102
     let qq105 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq79
     let qq115 := Real.log qq6
     let qq145 := Real.log qq9
     let qq146 := HeckeWeil.Money.scale 20480000 qq145
     have qq147 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payLeaf 0 61440000 qq102)
     have qq148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log 1)) _ qq147
     have qq149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq148
     let qq150 := HeckeWeil.Money.scale 20480000 qq84
     let qq151 := HeckeWeil.Money.scale 20480000 qq83
     let qq152 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (qq150 + qq151)
     let qq153 := HeckeWeil.Money.scale 20480000 qq81 + HeckeWeil.Money.scale 20480000 qq82
     let qq154 := HeckeWeil.Money.scale 20480000 qq80
     let qq155 := qq154 + HeckeWeil.Money.scale 20480000 qq79
     let qq156 := qq153 + qq155
     let qq157 := qq152 + qq156
     let qq158 := HeckeWeil.Money.scale 20480000 (Real.log qq7)
     let qq159 := HeckeWeil.Money.scale 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq158
     let qq160 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + qq159
     let qq161 := HeckeWeil.Money.scale 20480000 qq115
     let qq162 := qq161 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let qq163 := qq160 + qq162
     let qq164 := qq163 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq165 := HeckeWeil.Money.payLeft _ _ _ qq164 _ (HeckeWeil.Money.payLeft _ _ _ qq157 _ qq149)
     let qq166 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 102400000 (Real.log 1) + (qq146 + HeckeWeil.Money.scale 0 qq102))
     let qq167 := HeckeWeil.Money.scale 61440000 qq102
     let qq168 := HeckeWeil.Money.scale 102400000 (Real.log 1) + (qq146 + qq167)
     let qq169 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq168 + qq157 + qq164
     have qq170 := HeckeWeil.Money.payScale 20480000 3 (qq166 + qq157 + qq164) qq169 qq102 qq165
     have qq171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 20480000 qq150 _ qq151 qq84 (@HeckeWeil.Money.payLeaf 20480000 20480000 qq84))
     have qq172 := HeckeWeil.Money.payRight _ _ _ qq166 _ (HeckeWeil.Money.payLeft _ _ _ qq156 _ qq171)
     let qq174 := HeckeWeil.Money.scale 40960000 qq84
     let qq175 := qq174 + qq151
     let qq176 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq175
     have qq177 := HeckeWeil.Money.payRight _ _ _ qq176 _ (@HeckeWeil.Money.payLeft 20480000 _ qq153 qq155 qq82 (@HeckeWeil.Money.payRight 20480000 _ _ _ qq82 (@HeckeWeil.Money.payLeaf 0 20480000 qq82)))
     have qq178 := HeckeWeil.Money.payLeft _ _ _ qq164 _ (HeckeWeil.Money.payRight _ _ _ qq166 _ qq177)
     have qq179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 40960000 _ _ qq146 qq102 (@HeckeWeil.Money.payLeaf 0 40960000 qq102))
     have qq180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq179
     let qq181 := HeckeWeil.Money.scale 0 qq82
     let qq182 := HeckeWeil.Money.scale 20480000 qq81 + qq181 + qq155
     let qq183 := qq176 + qq182
     have qq184 := HeckeWeil.Money.payLeft _ _ _ qq164 _ (HeckeWeil.Money.payLeft _ _ _ qq183 _ qq180)
     let qq185 := HeckeWeil.Money.scale 40960000 qq102
     let qq186 := qq146 + qq185
     let qq187 := HeckeWeil.Money.scale 102400000 (Real.log 1) + qq186
     let qq188 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq187 + qq183 + qq164
     have qq189 := HeckeWeil.Money.payScale 20480000 2 (qq166 + qq183 + qq164) qq188 qq102 qq184
     have qq191 := HeckeWeil.Money.payLeaf 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq192 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq191
     have qq193 := HeckeWeil.Money.payLeft _ _ _ qq183 _ (HeckeWeil.Money.payLeft _ _ _ qq187 _ qq192)
     let qq194 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq187 + qq183
     let qq195 := qq194 + qq164
     have qq196 := HeckeWeil.Money.payScale 20480000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq195 qq188 1 (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq193)
     have qq197 := HeckeWeil.Money.payLeaf 20480000 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq197
     have qq199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1) _ qq198
     have qq200 := HeckeWeil.Money.payLeft _ _ _ qq183 _ (HeckeWeil.Money.payLeft _ _ _ qq187 _ qq199)
     have qq201 := HeckeWeil.Money.payScale 20480000 1 qq195 (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq187 + qq183 + qq164) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq200)
     have qq204 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq204
     have qq206 := HeckeWeil.Money.payRight _ _ _ qq160 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq205)
     have qq207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq206
     have qq209 := HeckeWeil.Money.payLeaf 40960000 61440000 (Real.log 1)
     have qq210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq186 _ qq209)
     let qq211 := qq161 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     have qq212 := HeckeWeil.Money.payLeft _ _ _ (qq160 + qq211 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ qq183 _ qq210)
     have qq214 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 20480000 _ qq160 qq211 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq159 _
       (@HeckeWeil.Money.payLeaf 0 20480000 _)))
     let qq215 := HeckeWeil.Money.scale 40960000 (Real.log 1) + qq186
     let qq216 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq215 + qq183
     let qq217 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + qq159
     have qq218 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq219 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq218
     have qq220 := HeckeWeil.Money.payRight _ _ _ qq217 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq219)
     have qq221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq220
     let qq222 := qq161 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let qq223 := qq217 + qq222
     let qq224 := qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq225 := qq216 + qq224
     have qq226 := HeckeWeil.Money.payScale 20480000 1 (qq216 + (qq217 + qq211 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) qq225 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payRight _ _ _ qq216 _ qq221)
     have qq227 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))
     have qq228 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ qq227
     have qq229 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq228
     have qq230 := HeckeWeil.Money.payRight _ _ _ qq216 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq229)
     have qq233 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))
     have qq234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ qq233
     have qq235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq234
     have qq236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq235
     have qq237 := HeckeWeil.Money.payRight _ _ _ qq216 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq236)
     let qq238 := qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq239 := qq216 + qq238
     have qq240 := HeckeWeil.Money.payScale 20480000 1 qq225 qq239 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) qq237
     have qq241 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
     have qq242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq241
     have qq243 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq242
     have qq244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq243
     have qq245 := HeckeWeil.Money.payRight _ _ _ qq216 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq244)
     have qq247 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389724290000 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq247
     have qq249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1) _ qq248
     have qq250 := HeckeWeil.Money.payLeft _ _ _ qq183 _ (HeckeWeil.Money.payLeft _ _ _ qq215 _ qq249)
     have qq251 := HeckeWeil.Money.payScale 20480000 21 qq239 (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390154370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq215 + qq183 + qq238) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq238 _ qq250)
     have qq252 := HeckeWeil.Money.payLeaf 40960000 20480000 (Real.log 1)
     have qq253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390154370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq186 _ qq252)
     have qq254 := HeckeWeil.Money.payLeft _ _ _ qq238 _ (HeckeWeil.Money.payLeft _ _ _ qq183 _ qq253)
     have qq256 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))
     have qq257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq256
     have qq258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq257
     have qq259 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq258
     let qq260 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390154370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 61440000 (Real.log 1) + qq186) + qq183
     have qq261 := HeckeWeil.Money.payRight _ _ _ qq260 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq259)
     have qq262 := HeckeWeil.Money.payScale 20480000 1 (qq260 + qq224) (qq260 + (qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) qq261
     have qq263 := HeckeWeil.Money.payLeaf 81920000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq263
     have qq265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq264
     have qq266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq265
     have qq267 := HeckeWeil.Money.payRight _ _ _ qq260 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq266)
     have qq270 := HeckeWeil.Money.payLeaf 102400000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq271 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq270
     have qq272 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq271
     have qq273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq272
     have qq274 := HeckeWeil.Money.payRight _ _ _ qq260 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq273)
     have qq275 := HeckeWeil.Money.payScale 20480000 3 (qq260 + (qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq260 + (qq223 + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 163840000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) qq274
     have qq276 := HeckeWeil.Money.payLeaf 430080000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq277 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq276
     have qq278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq277
     have qq279 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq278
     have qq280 := HeckeWeil.Money.payRight _ _ _ qq260 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq279)
     have qq282 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq282
     have qq284 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq283
     have qq285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq284
     have qq286 := HeckeWeil.Money.payRight _ _ _ qq260 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq285)
     have qq287 := HeckeWeil.Money.payLeaf 450560000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq287
     have qq289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq288
     have qq290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq289
     have qq291 := HeckeWeil.Money.payRight _ _ _ qq260 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq290)
     let qq292 := qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 860160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq293 := HeckeWeil.Money.payScale 81920000 5 (qq260 + (qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 450560000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq260 + qq292) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq291
     have qq294 := HeckeWeil.Money.payLeaf 61440000 81920000 (Real.log 1)
     have qq295 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390154370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq186 _ qq294)
     have qq296 := HeckeWeil.Money.payLeft _ _ _ qq292 _ (HeckeWeil.Money.payLeft _ _ _ qq183 _ qq295)
     have qq298 := HeckeWeil.Money.payLeaf 819200000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq298
     have qq300 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq299
     have qq301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq300
     let qq302 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390154370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 143360000 (Real.log 1) + qq186)
     let qq303 := qq302 + qq183
     have qq304 := HeckeWeil.Money.payRight _ _ _ qq303 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq301)
     let qq305 := qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq306 := HeckeWeil.Money.payScale 20480000 2 (qq303 + qq305) (qq303 + (qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq304
     have qq307 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq307
     have qq309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq308
     have qq310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq309
     have qq311 := HeckeWeil.Money.payRight _ _ _ qq303 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq310)
     have qq312 := HeckeWeil.Money.payRight _ _ _ qq302 _ (@HeckeWeil.Money.payLeft 20480000 qq176 _ qq182 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq175 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
     let qq314 := HeckeWeil.Money.scale 122880000 (Real.log 1) + qq186
     have qq315 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq315
     have qq317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1) _ qq316
     let qq318 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq175
     let qq319 := qq318 + qq182
     have qq320 := HeckeWeil.Money.payLeft _ _ _ qq319 _ (HeckeWeil.Money.payLeft _ _ _ qq314 _ qq317)
     let qq321 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq314
     let qq322 := qq321 + qq319
     have qq323 := HeckeWeil.Money.payScale 20480000 2 (qq322 + qq305)
       (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390154370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq314 + qq319 + qq305) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq305 _ qq320)
     have qq324 := HeckeWeil.Money.payLeaf 122880000 20480000 (Real.log 1)
     have qq325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390154370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq186 _ qq324)
     have qq326 := HeckeWeil.Money.payLeft _ _ _ qq305 _ (HeckeWeil.Money.payLeft _ _ _ qq319 _ qq325)
     have qq327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq307
     have qq328 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq327
     have qq329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq328
     have qq330 := HeckeWeil.Money.payRight _ _ _ qq322 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq329)
     let qq334 := HeckeWeil.Money.scale 0 qq81 + qq181 + qq155
     have qq335 := HeckeWeil.Money.payLeft _ _ _ qq151 _ (HeckeWeil.Money.payLeaf 20480000 20480000 qq84)
     have qq336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq335
     have qq337 := HeckeWeil.Money.payRight _ _ _ qq321 _ (HeckeWeil.Money.payLeft _ _ _ qq334 _ qq336)
     let qq338 := qq223 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq339 := HeckeWeil.Money.payRight _ _ _ qq318 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq155 qq81 (@HeckeWeil.Money.payLeft 20480000 _ _ qq181 qq81 (@HeckeWeil.Money.payLeaf 0 20480000 qq81)))
     have qq340 := HeckeWeil.Money.payLeft _ _ _ qq338 _ (HeckeWeil.Money.payRight _ _ _ qq321 _ qq339)
     have qq341 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq337) qq340
     have qq342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 20480000 qq151 _ qq150 qq83 (@HeckeWeil.Money.payLeaf 20480000 20480000 qq83))
     have qq343 := HeckeWeil.Money.payRight _ _ _ qq321 _ (HeckeWeil.Money.payLeft _ _ _ qq334 _ qq342)
     have qq345 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq346 := qq150 + HeckeWeil.Money.scale 40960000 qq83
     have qq347 := HeckeWeil.Money.payLeft _ _ _ qq334 _ (HeckeWeil.Money.payLeft _ _ _ qq346 _ qq345)
     have qq348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + (HeckeWeil.Money.scale 0 qq145 + qq185))) _ qq347
     have qq349 := HeckeWeil.Money.payLeft _ _ _ qq185 _ (HeckeWeil.Money.payLeaf 0 20480000 qq145)
     have qq350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ qq349
     have qq351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq350
     have qq352 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq346 + qq334) _ qq351
     have qq353 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq348) (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq352)
     have qq354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq145) _ (HeckeWeil.Money.payLeaf 40960000 20480000 qq102)
     have qq355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ qq354
     have qq356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq355
     let qq357 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq346
     have qq358 := HeckeWeil.Money.payLeft _ _ _ (qq357 + qq334) _ qq356
     have qq363 := fun (qq359 : 0 < qq60) => have qq362 := (fun (qq360 : qq54 ≤ 0) => have qq361 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame qq54 1) qq360 :); (HeckeWeil.Money.absurdLe _ _ qq361 qq359 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq362 :)
     have qq369 := fun (qq364 : 0 < qq66) (qq365 : 0 ≤ qq4) => have qq368 := (fun (qq366 : qq60 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq366 qq365) qq364 :); (HeckeWeil.Money.refuteLe _ _ qq368 :)
     have qq373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 qq79) _ (HeckeWeil.Money.payLeaf 0 20480000 qq80)
     have qq374 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq81 + qq181) _ qq373
     let qq375 := HeckeWeil.Money.scale 122880000 (Real.log 1) + (HeckeWeil.Money.scale 0 qq145 + qq167)
     let qq376 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq375
     have qq377 := HeckeWeil.Money.payRight _ _ _ qq376 _ (HeckeWeil.Money.payRight _ _ _ qq357 _ qq374)
     have qq378 := HeckeWeil.Money.payLeft _ _ _ qq181 _ (HeckeWeil.Money.payLeaf 0 20480000 qq81)
     have qq379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq80 + HeckeWeil.Money.scale 20480000 qq79) _ qq378
     have qq380 := HeckeWeil.Money.payRight _ _ _ qq376 _ (HeckeWeil.Money.payRight _ _ _ qq357 _ qq379)
     have qq381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 qq81) _ (HeckeWeil.Money.payLeaf 0 20480000 qq82)
     have qq382 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq80 + HeckeWeil.Money.scale 20480000 qq79) _ qq381
     have qq383 := HeckeWeil.Money.payRight _ _ _ qq376 _ (HeckeWeil.Money.payRight _ _ _ qq357 _ qq382)
     have qq384 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq380) (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq383)
     have qq389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq80) _ (HeckeWeil.Money.payLeaf 0 20480000 qq79)
     have qq390 := HeckeWeil.Money.payRight _ _ _ qq357 _ (HeckeWeil.Money.payRight _ _ _ qq153 _ qq389)
     have qq391 := HeckeWeil.Money.payLeft _ _ _ qq338 _ (HeckeWeil.Money.payRight _ _ _ qq376 _ qq390)
     have qq392 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))
     have qq393 := HeckeWeil.Money.payLeft _ _ _ qq222 _ (HeckeWeil.Money.payLeft _ _ _ qq159 _ qq392)
     have qq394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq393
     let qq395 := HeckeWeil.Money.scale 0 qq79
     have qq396 := HeckeWeil.Money.payRight _ _ _ (qq376 + (qq357 + (qq153 + (HeckeWeil.Money.scale 0 qq80 + qq395)))) _ qq394
     have qq397 := HeckeWeil.Money.payRight _ _ _ qq376 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq357 qq80 (@HeckeWeil.Money.payRight 20480000 _ _ qq153 qq80 (@HeckeWeil.Money.payLeft 20480000 _ qq154 qq395 qq80
       (HeckeWeil.Money.payLeaf 0 20480000 qq80))))
     have qq398 := HeckeWeil.Money.payLeft _ _ _ (qq160 + qq222 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ qq397
     have qq399 := HeckeWeil.Money.DB.scaleSame 2999999999999999999999 0 qq77
     let qq402 := HeckeWeil.Money.scale 0 qq115 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     have qq403 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq403)
     have qq405 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq402 _ qq404)
     let qq406 := qq153 + (qq154 + qq395)
     let qq407 := qq357 + qq406
     let qq408 := qq376 + qq407
     have qq409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _
       (HeckeWeil.Money.payLeaf 0 20480000 qq115)
     have qq410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq160 _ qq409)
     have qq411 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq408 _ qq405) (HeckeWeil.Money.payRight _ _ _ qq408 _ qq410)
     have qq412 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log qq7)
     have qq413 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq412
     have qq414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))) _ qq413
     have qq415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq402 _ qq414)
     have qq418 := HeckeWeil.Money.payLeaf 0 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1
     have qq419 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq418
     have qq420 := HeckeWeil.Money.payLeft _ _ _ qq407 _ (HeckeWeil.Money.payLeft _ _ _ qq375 _ qq419)
     let qq421 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 40960000
       (Real.log qq7))
     let qq422 := qq421 + qq402 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq423 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq375 + qq407 + qq422
     have qq424 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999038829676 6931 qq423 (qq408 + qq422) 1 (HeckeWeil.Money.payLeft _ _ _ qq422 _ qq420)
     have qq425 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990390113410000 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388296760000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq426 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq425
     have qq427 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq426
     have qq428 := HeckeWeil.Money.payLeft _ _ _ qq407 _ (HeckeWeil.Money.payLeft _ _ _ qq375 _ qq427)
     let qq429 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999980778410170000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq375 + qq407 + qq422
     have qq430 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999038829676 10000 qq423 qq429 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq422 _ qq428)
     have qq433 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388726840000 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990389683330000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq433
     have qq435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq434
     have qq436 := HeckeWeil.Money.payLeft _ _ _ qq407 _ (HeckeWeil.Money.payLeft _ _ _ qq375 _ qq435)
     let qq437 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388726840000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq375 + qq407 + qq422
     have qq438 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999038968333 10000 qq437 qq429 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq422 _ qq436)
     have qq439 := HeckeWeil.Money.payLeaf 0 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1
     have qq440 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388726840000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq439
     have qq441 := HeckeWeil.Money.payLeft _ _ _ qq407 _ (HeckeWeil.Money.payLeft _ _ _ qq375 _ qq440)
     let qq442 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388726840000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq375 + qq407
     let qq443 := qq442 + qq422
     have qq444 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999038968333 6932 qq437 qq443 1 (HeckeWeil.Money.payLeft _ _ _ qq422 _ qq441)
     have qq446 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 20480000 _ qq402 qq421 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ qq219))
     let qq447 := qq421 + (HeckeWeil.Money.scale 0 qq115 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq448 := qq442 + qq447
     have qq449 := HeckeWeil.Money.payScale 5000 4096 qq448 qq443 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payRight _ _ _ qq442 _ qq446)
     have qq450 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388726840000 32465000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq451 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq450
     have qq452 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1) _ qq451
     have qq453 := HeckeWeil.Money.payLeft _ _ _ qq407 _ (HeckeWeil.Money.payLeft _ _ _ qq375 _ qq452)
     let qq454 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388759305000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq375 + qq407
     have qq455 := HeckeWeil.Money.payScale 5000 6493 qq448 (qq454 + qq447) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq447 _ qq453)
     have qq457 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq115) _ qq205
     have qq458 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq421 _ qq457)
     have qq459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 20480000 _ qq162 qq421 qq115 (@HeckeWeil.Money.payLeft 20480000 _ qq161 _ qq115
       (HeckeWeil.Money.payLeaf 0 20480000 qq115)))
     have qq462 := HeckeWeil.Money.payLeft _ _ _ qq167 _ (HeckeWeil.Money.payLeaf 0 20480000 qq145)
     have qq463 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ qq462
     have qq464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388759305000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq463
     let qq465 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + qq158) + qq162 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq466 := HeckeWeil.Money.payLeft _ _ _ qq465 _ (HeckeWeil.Money.payLeft _ _ _ qq407 _ qq464)
     have qq468 := HeckeWeil.Money.payLeaf 102400000 20480000 (Real.log 1)
     have qq469 := HeckeWeil.Money.payLeft _ _ _ (qq146 + qq167) _ qq468
     have qq470 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388759305000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq469
     have qq471 := HeckeWeil.Money.payLeft _ _ _ qq465 _ (HeckeWeil.Money.payLeft _ _ _ qq407 _ qq470)
     have qq472 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388759305000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq473 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq472
     have qq474 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1) _ qq473
     have qq475 := HeckeWeil.Money.payLeft _ _ _ qq407 _ (HeckeWeil.Money.payLeft _ _ _ qq168 _ qq474)
     let qq476 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388800265000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq168
     let qq477 := qq476 + qq407
     have qq478 := HeckeWeil.Money.payScale 20480000 2 (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388759305000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq168 + qq407 + qq465) (qq477 + qq465) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq475)
     have qq479 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq478 (@HeckeWeil.Money.payRight 20480000 qq465 _ qq477 _ (@HeckeWeil.Money.payLeft 20480000 _ qq163 _ _ (@HeckeWeil.Money.payLeft 20480000 _ qq160 qq162 _ qq404)))
     have qq481 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 20480000 qq151 _ qq150 qq83 (@HeckeWeil.Money.payLeaf 20480000 20480000 qq83))
     have qq482 := HeckeWeil.Money.payRight _ _ _ qq476 _ (HeckeWeil.Money.payLeft _ _ _ qq406 _ qq481)
     let qq483 := qq163 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq484 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388800265000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq485 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq484
     have qq486 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1) _ qq485
     let qq487 := qq152 + qq406
     have qq488 := HeckeWeil.Money.payLeft _ _ _ qq487 _ (HeckeWeil.Money.payLeft _ _ _ qq168 _ qq486)
     let qq489 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1 + (HeckeWeil.Money.scale 20480000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388820745000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq168
     have qq490 := HeckeWeil.Money.payScale 20480000 1 (qq476 + qq487 + qq483) (qq489 + qq487 + qq483) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq483 _ qq488)
     have qq491 := HeckeWeil.Money.payRight _ _ _ qq152 _ (@HeckeWeil.Money.payRight 20480000 _ qq155 qq153 qq79 (@HeckeWeil.Money.payRight 20480000 qq395 _ qq154 qq79 (HeckeWeil.Money.payLeaf 0 20480000 qq79)))
     have qq492 := HeckeWeil.Money.payLeft _ _ _ qq483 _ (HeckeWeil.Money.payRight _ _ _ qq489 _ qq491)
     have qq495 := HeckeWeil.Money.payLeaf 430080000 389120000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq496 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq495
     have qq497 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq496
     have qq498 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)))) _ qq497
     let qq499 := qq489 + qq157
     have qq500 := HeckeWeil.Money.payRight _ _ _ qq499 _ (HeckeWeil.Money.payRight _ _ _ qq163 _ qq498)
     let qq501 := qq499 + qq164
     have qq502 := HeckeWeil.Money.payScale 95000 4096 qq501 (qq499 + qq483) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq500
     have qq503 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990388820745000 903545000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq504 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq503
     have qq505 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993338128484356 1) _ qq504
     have qq506 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payLeft _ _ _ qq168 _ qq505)
     have qq507 := HeckeWeil.Money.payScale 95000 9511 qq501 qq169 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq506)
     have qq513 := fun (qq72 : qq73 = qq74 → qq31 = qq7 → 0 < qq54 → qq9 ≤ qq31 → 0 < qq7) (qq75 : qq79 = Real.log
       (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) + qq80 → qq80 = qq81 + qq82 → 0 < qq54 → qq83 = qq84 + qq81 → 0 < qq66 → qq91 = qq93 → qq92 = qq96 → qq95 = qq98 → HeckeWeil.Money.scale 6492 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) → HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3124 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) → Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) → Real.log (HeckeWeil.Money.NormLemma.qp 5 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0) → HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → qq66 < qq99 → qq99 = qq99 → qq97 = HeckeWeil.Money.scale 2000 qq100 → qq94 = -qq101 → qq101 = HeckeWeil.Money.scale 4000 qq100 → qq100 = qq74 → qq82 = qq103 → qq84 = qq104 → qq73 = qq74 → qq83 ≤ qq105)
       (qq106 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq107 : qq7 ≤ qq9) (qq108 : qq91 = qq93) (qq109 : qq92 = qq96)
       (qq110 : qq95 = qq98) (qq111 : qq9 ≤ qq31) (qq112 : qq31 = qq7) (qq113 : 0 ≤ qq4) (qq114 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq115) (qq116 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq117 : HeckeWeil.Money.scale 6492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0))) (qq118 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq119 : HeckeWeil.Money.scale 9510
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (qq120 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq121 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq122 : Real.log (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1) (qq123 : Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3
       (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (qq124 : Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) (qq125 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq126 : Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) (qq127 : Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) (qq128 : Real.log (HeckeWeil.Money.NormLemma.qp 5 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
       (qq129 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq130 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (qq131 : Real.log 1 = 0) (qq132 : 0 < qq4) (qq133 : qq66 < qq99) (qq134 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq135 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq136 : qq99 = qq99) (qq137 : qq97 = HeckeWeil.Money.scale 2000 qq100) (qq138 : qq94 = -qq101) (qq139 : qq101 = HeckeWeil.Money.scale 4000 qq100) (qq140 : qq100 = qq74) (qq141 : qq82 = qq103) (qq142 : qq84 = qq104)
       (qq143 : qq73 = qq74) => have qq173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq170 (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq172) (HeckeWeil.Money.flipEq _ _ qq142) :); have qq190 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq178 qq189
       (HeckeWeil.Money.weakenEq _ _ qq141) :); have qq202 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq196 qq201 (@HeckeWeil.Money.flipEq _ _ qq135) :); have qq203 := (HeckeWeil.Money.stepLL _ _ _ qq173
       (HeckeWeil.Money.stepLL _ _ _ qq190 qq202) :); have qq208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq200) (HeckeWeil.Money.payRight _ _ _ qq194 _ qq207) (@HeckeWeil.Money.flipEq _ _ qq134) :);
       have qq213 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq212 (@HeckeWeil.Money.payZero 61440000 _) (HeckeWeil.Money.weakenEq _ _ qq131) :); have qq231 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq216 _ qq214)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq226 qq230) (@HeckeWeil.Money.weakenEq _ _ qq127) :); have qq232 := (HeckeWeil.Money.stepLL _ _ _ qq208 (HeckeWeil.Money.stepLL _ _ _ qq213 qq231) :);
       have qq246 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq230 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq240 qq245) (@HeckeWeil.Money.weakenEq _ _ qq126) :); have qq255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq245
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq251 qq254) (@HeckeWeil.Money.weakenEq _ _ qq125) :); have qq268 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 qq224 qq238 _ _
       (HeckeWeil.Money.payRight _ _ _ qq223 _ qq236)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq262 qq267) (@HeckeWeil.Money.weakenEq _ _ qq124) :); have qq269 := (HeckeWeil.Money.stepLL _ _ _ qq246
       (HeckeWeil.Money.stepLL _ _ _ qq255 qq268) :); have qq281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ qq260 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq223 _
       (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ qq258))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq275 qq280) (@HeckeWeil.Money.weakenEq _ _ qq123) :); have qq297 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq286
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq293 qq296) (@HeckeWeil.Money.weakenEq _ _ qq122) :); have qq313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq306 qq311)
       (HeckeWeil.Money.payLeft _ _ _ qq305 _ qq312) (@HeckeWeil.Money.flipEq _ _ qq121) :); have qq331 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq323 qq326) qq330 (@HeckeWeil.Money.flipEq _ _ qq120) :);
       have qq332 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq281 qq297) (HeckeWeil.Money.stepLL _ _ _ qq313 qq331) :); have qq333 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq203 qq232)
       (HeckeWeil.Money.stepLL _ _ _ qq269 qq332) :); have qq431 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq424 qq430 qq130 :); have qq445 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq438 qq444 qq129 :);
       have qq456 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq449 qq455 qq116 :); have qq460 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq454 _ qq458) (HeckeWeil.Money.payRight _ _ _ qq454 _ qq459) qq114 :);
       have qq461 := (HeckeWeil.Money.stepTL _ _ _ qq445 (HeckeWeil.Money.stepLL _ _ _ qq456 qq460) :); have qq480 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq471 qq479 qq106 :);
       have qq508 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq502 qq507 qq118 :); have qq512 := (fun (qq144 : 0 < qq66) => have qq344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq341 (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq343)
       (@HeckeWeil.Money.flipEq qq83 _ (@HeckeWeil.Money.DB.mulLogP qq60 qq4 qq144)) :); have qq370 := (HeckeWeil.Money.protectCut _ qq363 (HeckeWeil.Money.protectCut _ qq369 qq144 qq113) :); have qq371 := (HeckeWeil.Money.flipEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ qq370) :); have qq372 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq353 (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq358) qq371 :); have qq385 := (HeckeWeil.Money.DB.mulPP _ _ qq132
       (HeckeWeil.Money.DB.evenPos _ 2 qq370) :); have qq386 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq385) :); have qq387 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq377) qq384 qq386 :); have qq388 := (HeckeWeil.Money.stepLL _ _ _ qq344 (HeckeWeil.Money.stepLL _ _ _ qq372 qq387) :); have qq400 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.DB.Same.pos qq399 qq385) :); have qq401 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq391 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq396 qq398) (HeckeWeil.Money.weakenEq _ _ qq400) :);
       have qq416 := (HeckeWeil.Money.DB.mulLogP _ _ (qq72 qq143 qq112 qq370 qq111) :); have qq417 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq411 (HeckeWeil.Money.payRight _ _ _ qq408 _ qq415) (HeckeWeil.Money.flipEq _ _ qq416) :);
       have qq432 := (HeckeWeil.Money.stepLT _ _ _ qq401 (HeckeWeil.Money.stepLT _ _ _ qq417 qq431) :); have qq467 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ qq454 _
       (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ qq421 qq162 _ qq414))) qq466 (@HeckeWeil.Money.Bridge.cmpLe _ qq7 _ (HeckeWeil.Money.Bridge.right qq7) _ qq9 qq145 (HeckeWeil.Money.Bridge.right qq9)
       (qq72 qq143 qq112 qq370 qq111) qq107) :); have qq493 := (qq75 qq400 (HeckeWeil.Money.DB.mulLogP _ _ qq385) qq370
       (HeckeWeil.Money.DB.mulLogP _ _ qq144) qq144 qq108 qq109 qq110 qq117 qq119 qq122 qq123 qq124 qq125 qq126 qq127 qq128 qq129 qq130 qq131 qq133 qq136 qq137 qq138 qq139 qq140 qq141 qq142 qq143 :);
       have qq494 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq483 _ qq482) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq490 qq492) qq493 :); have qq509 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq467 qq480) (HeckeWeil.Money.stepLL _ _ _ qq494 qq508) :); have qq510 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq388 qq432) (HeckeWeil.Money.stepTL _ _ _ qq461 qq509) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq333 qq510) :) :); (HeckeWeil.Money.refuteLt _ _ qq512 :)
     let qq519 := HeckeWeil.Money.scale 0 qq54
     let qq520 := HeckeWeil.Money.scale 100 qq7 + HeckeWeil.Money.scale 100 qq31
     let qq521 := qq74 + qq519 + qq520
     have qq522 := HeckeWeil.Money.payScale 1 1 qq521 (qq74 + qq73 + qq520) qq54 (@HeckeWeil.Money.payLeft 1 _ _ _ qq54 (@HeckeWeil.Money.payRight 1 _ qq73 qq74 qq54 (@HeckeWeil.Money.payLeaf 0 1 qq54)))
     have qq523 := HeckeWeil.Money.payScale 1 100 qq521 (HeckeWeil.Money.scale 200 qq9 + qq519 + qq520) qq9 (@HeckeWeil.Money.payLeft 100 _ _ qq520 qq9 (@HeckeWeil.Money.payLeft 100 qq74 _ qq519 qq9 (@HeckeWeil.Money.payLeaf 100 100 qq9)))
     have qq525 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq7) _ (HeckeWeil.Money.payLeaf 0 100 qq31)
     have qq526 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq9 + qq519) _ qq525
     have qq527 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq31) _ (HeckeWeil.Money.payLeaf 100 100 qq7)
     have qq528 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq9 + qq519) _ qq527
     have qq530 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq9 + qq519 + (HeckeWeil.Money.scale 200 qq7 + HeckeWeil.Money.scale 0 qq31))
     have qq531 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq9) _ (HeckeWeil.Money.payLeaf 0 1 qq54)
     have qq532 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq7 + HeckeWeil.Money.scale 0 qq31) _ qq531
     have qq538 := fun (qq514 : qq73 = qq74) (qq515 : qq31 = qq7) (qq516 : 0 < qq54) (qq517 : qq9 ≤ qq31) => have qq524 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq522 qq523 (HeckeWeil.Money.weakenEq _ _ qq514) :);
       have qq529 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq526 qq528 (HeckeWeil.Money.weakenEq _ _ qq515) :); have qq533 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq530 qq532 qq516 :); have qq534 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 100 _ _ _ qq9 (@HeckeWeil.Money.payLeft 100 qq74 _ qq73 qq9 (@HeckeWeil.Money.payLeaf 100 100 qq9))) (@HeckeWeil.Money.payRight 100 _ qq520 _ qq31 qq525) qq517 :); have qq537 := (fun (qq518 : qq7 ≤ 0) =>
       have qq535 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq7 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq7 qq527) (@HeckeWeil.Money.payZero 100 _) qq518) qq534 :); have qq536 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq524 qq529) (HeckeWeil.Money.stepTL _ _ _ qq533 qq535) :); (HeckeWeil.Money.crash _ qq536 :) :); (HeckeWeil.Money.refuteLe _ _ qq537 :)
     let qq540 := HeckeWeil.Money.scale 2 qq78
     let qq541 := HeckeWeil.Money.scale 2 qq90
     let qq572 := HeckeWeil.Money.scale 122880000 qq102
     let qq573 := qq572 + qq174
     let qq574 := HeckeWeil.Money.scale 30301823240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq573
     have qq575 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000 qq9) _ (HeckeWeil.Money.payLeaf 0 40960000000 qq54)
     have qq576 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21002165298268 1) _ qq575
     let qq577 := HeckeWeil.Money.scale 61440000 qq83
     let qq578 := HeckeWeil.Money.scale 61440000 qq81 + HeckeWeil.Money.scale 61440000 qq82
     let qq579 := HeckeWeil.Money.scale 61440000 qq80
     let qq580 := qq579 + HeckeWeil.Money.scale 61440000 qq79
     let qq581 := HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 81920000000 qq100
     let qq582 := qq580 + qq581
     let qq583 := qq577 + qq578 + qq582
     have qq584 := HeckeWeil.Money.payLeft _ _ _ qq583 _ (HeckeWeil.Money.payLeft _ _ _ qq574 _ qq576)
     let qq585 := HeckeWeil.Money.scale 20480000 qq101
     let qq586 := HeckeWeil.Money.scale 20480000 qq97
     let qq587 := qq585 + (HeckeWeil.Money.scale 20480000 qq94 + qq586)
     let qq588 := HeckeWeil.Money.scale 20480000 qq92
     let qq589 := HeckeWeil.Money.scale 20480000 qq95 + qq588
     let qq590 := HeckeWeil.Money.scale 20480000 qq91
     let qq591 := qq589 + (qq590 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0)))
     let qq592 := qq587 + qq591 + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     let qq593 := HeckeWeil.Money.scale 4096000000000 qq9 + qq519
     let qq594 := HeckeWeil.Money.scale 21002165298268 1 + qq593
     let qq595 := qq594 + qq574 + qq583 + qq592
     let qq596 := HeckeWeil.Money.scale 21002165298268 1 + (HeckeWeil.Money.scale 4096000000000 qq9 + HeckeWeil.Money.scale 40960000000 qq54)
     let qq597 := qq596 + qq574
     have qq598 := HeckeWeil.Money.payScale 40960000000 1 qq595 (qq597 + qq583 + qq592) qq54 (HeckeWeil.Money.payLeft _ _ _ qq592 _ qq584)
     have qq599 := HeckeWeil.Money.payLeaf 4096000000000 4096000000000 qq9
     have qq600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21002165298268 1) _ (HeckeWeil.Money.payLeft _ _ _ qq519 _ qq599)
     have qq601 := HeckeWeil.Money.payLeft _ _ _ qq583 _ (HeckeWeil.Money.payLeft _ _ _ qq574 _ qq600)
     let qq602 := HeckeWeil.Money.scale 21002165298268 1 + (HeckeWeil.Money.scale 8192000000000 qq9 + qq519)
     have qq603 := HeckeWeil.Money.payScale 40960000000 100 qq595 (qq602 + qq574 + qq583 + qq592) qq9 (HeckeWeil.Money.payLeft _ _ _ qq592 _ qq601)
     have qq605 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30301823240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 40960000 _ qq174 qq572 qq84
       (@HeckeWeil.Money.payLeaf 0 40960000 qq84))
     have qq606 := HeckeWeil.Money.payLeft _ _ _ qq583 _ (HeckeWeil.Money.payRight _ _ _ qq602 _ qq605)
     have qq607 := HeckeWeil.Money.payLeaf 122880000 122880000 qq102
     let qq608 := HeckeWeil.Money.scale 0 qq84
     have qq609 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30301823240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq608 _ qq607)
     have qq610 := HeckeWeil.Money.payLeft _ _ _ qq583 _ (HeckeWeil.Money.payRight _ _ _ qq602 _ qq609)
     let qq611 := qq572 + qq608
     let qq612 := HeckeWeil.Money.scale 30301823240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq611
     let qq613 := qq602 + qq612
     have qq614 := HeckeWeil.Money.payScale 40960000 3 (qq613 + qq583 + qq592) (qq602 + (HeckeWeil.Money.scale 30301823240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000
       (Real.log 1) + (HeckeWeil.Money.scale 245760000 qq102 + qq608)) + qq583 + qq592) qq102 (HeckeWeil.Money.payLeft _ _ _ qq592 _ qq610)
     have qq616 := HeckeWeil.Money.payLeft _ _ _ qq582 _ (@HeckeWeil.Money.payRight 61440000 qq578 _ qq577 qq82 (@HeckeWeil.Money.payRight 61440000 _ _ _ qq82 (@HeckeWeil.Money.payLeaf 61440000 61440000 qq82)))
     have qq617 := HeckeWeil.Money.payLeft _ _ _ qq592 _ (HeckeWeil.Money.payRight _ _ _ qq613 _ qq616)
     let qq620 := qq594 + qq612
     let qq621 := HeckeWeil.Money.scale 122880000 qq82
     let qq622 := qq577 + (HeckeWeil.Money.scale 61440000 qq81 + qq621)
     let qq623 := qq622 + qq582
     let qq624 := qq620 + qq623
     have qq625 := HeckeWeil.Money.payScale 40960000000 100 (qq624 + qq592) (qq613 + qq623 + qq592) qq9 (@HeckeWeil.Money.payLeft 4096000000000 _ _ qq592 qq9 (@HeckeWeil.Money.payLeft 4096000000000 _ qq613 _ qq9
       (@HeckeWeil.Money.payLeft 4096000000000 qq594 qq602 qq612 qq9 qq600)))
     have qq626 := HeckeWeil.Money.payRight _ _ _ qq622 _ (@HeckeWeil.Money.payRight 40960000000 qq581 _ qq580 qq100 (@HeckeWeil.Money.payRight 40960000000 _ _ _ qq100 (@HeckeWeil.Money.payLeaf 81920000000 40960000000 qq100)))
     have qq627 := HeckeWeil.Money.payLeft _ _ _ qq592 _ (HeckeWeil.Money.payRight _ _ _ qq620 _ qq626)
     have qq629 := HeckeWeil.Money.payLeaf 40960000000 81920000000 qq100
     have qq630 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0))) _ qq629
     have qq631 := HeckeWeil.Money.payRight _ _ _ qq622 _ (HeckeWeil.Money.payRight _ _ _ qq580 _ qq630)
     have qq632 := HeckeWeil.Money.payLeft _ _ _ qq592 _ (HeckeWeil.Money.payRight _ _ _ qq620 _ qq631)
     let qq633 := qq620 + (qq622 + (qq580 + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 40960000000 qq100)))
     have qq634 := HeckeWeil.Money.payScale 20480000 4000 (qq633 + qq592) (qq620 + (qq622 + (qq580 + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 122880000000 qq100))) + qq592) qq100 qq632
     have qq635 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (@HeckeWeil.Money.payLeft 20480000 qq587 _ qq591 qq101 (@HeckeWeil.Money.payLeft 20480000 qq585 _ _ qq101
       (@HeckeWeil.Money.payLeaf 20480000 20480000 qq101)))
     have qq637 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 qq101) _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq586 qq94 (@HeckeWeil.Money.payLeaf 0 20480000 qq94))
     have qq638 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq591 _ qq637)
     let qq639 := HeckeWeil.Money.scale 0 qq94
     have qq640 := HeckeWeil.Money.payLeft _ _ _ (qq639 + qq586) _ (HeckeWeil.Money.payLeaf 20480000 20480000 qq101)
     have qq641 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq591 _ qq640)
     have qq642 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq633 _ qq641)
     have qq644 := HeckeWeil.Money.payLeft _ _ _ qq591 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq585 qq97 (@HeckeWeil.Money.payRight 20480000 _ qq586 qq639 qq97 (@HeckeWeil.Money.payLeaf 0 20480000 qq97)))
     have qq645 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq644
     have qq646 := HeckeWeil.Money.payRight _ _ _ qq622 _ (@HeckeWeil.Money.payRight 40960000000 _ qq581 qq580 qq100 (@HeckeWeil.Money.payRight 40960000000 _ _ _ qq100 (@HeckeWeil.Money.payLeaf 40960000000 40960000000 qq100)))
     let qq647 := qq585 + (qq639 + HeckeWeil.Money.scale 0 qq97)
     let qq648 := qq647 + qq591 + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have qq649 := HeckeWeil.Money.payLeft _ _ _ qq648 _ (HeckeWeil.Money.payRight _ _ _ qq620 _ qq646)
     have qq650 := HeckeWeil.Money.payScale 20480000 2000 (qq633 + qq648) (qq624 + qq648) qq100 qq649
     have qq653 := HeckeWeil.Money.payLeaf 307200000 307200000 (Real.log 1)
     have qq654 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30301823240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq653
     have qq655 := HeckeWeil.Money.payRight _ _ _ qq594 _ (HeckeWeil.Money.payLeft _ _ _ qq611 _ qq654)
     have qq656 := HeckeWeil.Money.payLeft _ _ _ qq648 _ (HeckeWeil.Money.payLeft _ _ _ qq623 _ qq655)
     have qq658 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))
     have qq659 := HeckeWeil.Money.payRight _ _ _ qq589 _ (HeckeWeil.Money.payRight _ _ _ qq590 _ qq658)
     have qq660 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq647 _ qq659)
     let qq661 := qq594 + (HeckeWeil.Money.scale 30301823240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 614400000 (Real.log 1) + qq611) + qq623
     have qq662 := HeckeWeil.Money.payLeaf 30301823240000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq663 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 614400000 (Real.log 1)) _ qq662
     have qq664 := HeckeWeil.Money.payRight _ _ _ qq594 _ (HeckeWeil.Money.payLeft _ _ _ qq611 _ qq663)
     let qq665 := qq590 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))
     let qq666 := qq647 + (qq589 + qq665)
     let qq667 := qq666 + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have qq668 := HeckeWeil.Money.payLeft _ _ _ qq667 _ (HeckeWeil.Money.payLeft _ _ _ qq623 _ qq664)
     let qq669 := qq594 + (HeckeWeil.Money.scale 30301843720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 614400000 (Real.log 1) + qq611)
     let qq670 := qq669 + qq623
     have qq671 := HeckeWeil.Money.payScale 20480000 1 (qq661 + qq667) (qq670 + qq667) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq668
     have qq672 := HeckeWeil.Money.payLeaf 61440000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq673 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq672
     have qq674 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq673
     have qq675 := HeckeWeil.Money.payRight _ _ _ qq670 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq674)
     have qq677 := HeckeWeil.Money.payLeaf 20480000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq678 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq677
     have qq679 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq678
     have qq680 := HeckeWeil.Money.payRight _ _ _ qq670 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq679)
     let qq681 := qq666 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have qq682 := HeckeWeil.Money.payScale 61440000 1 (qq670 + qq681) (qq670 + (qq666 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) qq680
     have qq683 := HeckeWeil.Money.payLeaf 0 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))
     have qq684 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq683
     have qq685 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq684
     have qq686 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq685
     have qq687 := HeckeWeil.Money.payRight _ _ _ qq670 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq686)
     have qq688 := HeckeWeil.Money.payRight _ _ _ qq622 _ (@HeckeWeil.Money.payRight 61440000 qq581 _ qq580 _ (@HeckeWeil.Money.payLeft 61440000 _ _ _ _ (@HeckeWeil.Money.payLeaf 61440000 61440000 _)))
     have qq689 := HeckeWeil.Money.payLeft _ _ _ qq681 _ (HeckeWeil.Money.payRight _ _ _ qq669 _ qq688)
     have qq692 := HeckeWeil.Money.payLeaf 0 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))
     have qq693 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq692
     have qq694 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq693
     have qq695 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq694
     let qq696 := qq580 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 81920000000 qq100)
     let qq697 := qq622 + qq696
     let qq698 := qq669 + qq697
     have qq699 := HeckeWeil.Money.payRight _ _ _ qq698 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq695)
     have qq700 := HeckeWeil.Money.payScale 61440000 1 (qq698 + (qq666 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (qq698 + (qq666 + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) qq699
     have qq701 := HeckeWeil.Money.payLeaf 0 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
     have qq702 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ qq701
     have qq703 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq702
     have qq704 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq703
     have qq705 := HeckeWeil.Money.payRight _ _ _ qq698 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq704)
     have qq706 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq683
     have qq707 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq706
     have qq708 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq707
     have qq709 := HeckeWeil.Money.payRight _ _ _ qq698 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq708)
     have qq711 := HeckeWeil.Money.payLeaf 30300553480000 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq712 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 552960000 (Real.log 1)) _ qq711
     have qq713 := HeckeWeil.Money.payRight _ _ _ qq594 _ (HeckeWeil.Money.payLeft _ _ _ qq611 _ qq712)
     let qq714 := qq666 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have qq715 := HeckeWeil.Money.payLeft _ _ _ qq714 _ (HeckeWeil.Money.payLeft _ _ _ qq697 _ qq713)
     let qq716 := qq594 + (HeckeWeil.Money.scale 30300553480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 552960000 (Real.log 1) + qq611) + qq697
     have qq717 := HeckeWeil.Money.payScale 61440000 21 (qq716 + qq714) (qq594 + (HeckeWeil.Money.scale 30301843720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 552960000 (Real.log 1) + qq611) + qq697 + qq714)
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq715
     have qq718 := HeckeWeil.Money.payLeaf 552960000 61440000 (Real.log 1)
     have qq719 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30301843720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq718
     have qq720 := HeckeWeil.Money.payRight _ _ _ qq594 _ (HeckeWeil.Money.payLeft _ _ _ qq611 _ qq719)
     have qq721 := HeckeWeil.Money.payLeft _ _ _ qq714 _ (HeckeWeil.Money.payLeft _ _ _ qq697 _ qq720)
     have qq723 := HeckeWeil.Money.payLeaf 0 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))
     have qq724 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq723
     have qq725 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq724
     have qq726 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq725
     have qq727 := HeckeWeil.Money.payRight _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq726)
     have qq728 := HeckeWeil.Money.payScale 61440000 1 (qq716 + (qq666 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 184320000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (qq716 + (qq666 + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) qq727
     have qq729 := HeckeWeil.Money.payLeaf 184320000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq730 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq729
     have qq731 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq730
     have qq732 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq731
     have qq733 := HeckeWeil.Money.payRight _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq732)
     have qq734 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ qq692
     have qq735 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ qq734
     have qq736 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq735
     have qq737 := HeckeWeil.Money.payRight _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq736)
     have qq739 := HeckeWeil.Money.payLeaf 0 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq740 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq739
     have qq741 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq740
     have qq742 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq741
     have qq743 := HeckeWeil.Money.payRight _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq742)
     have qq744 := HeckeWeil.Money.payScale 61440000 3 (qq716 + (qq666 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (qq716 + (qq666 + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) qq743
     have qq745 := HeckeWeil.Money.payLeaf 1228800000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq746 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq745
     have qq747 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq746
     have qq748 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq747
     have qq749 := HeckeWeil.Money.payRight _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq748)
     have qq750 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq724
     have qq751 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq750
     have qq752 := HeckeWeil.Money.payRight _ _ _ qq716 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq751)
     have qq756 := HeckeWeil.Money.payLeaf 0 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq757 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq756
     have qq758 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq757
     have qq759 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq758
     let qq760 := qq594 + (HeckeWeil.Money.scale 30300553480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq611)
     let qq761 := qq760 + qq697
     have qq762 := HeckeWeil.Money.payRight _ _ _ qq761 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq759)
     let qq763 := qq666 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have qq764 := HeckeWeil.Money.payScale 245760000 5 (qq761 + (qq666 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (qq761 + qq763) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq762
     have qq765 := HeckeWeil.Money.payLeaf 307200000 245760000 (Real.log 1)
     have qq766 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30300553480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq765
     have qq767 := HeckeWeil.Money.payRight _ _ _ qq594 _ (HeckeWeil.Money.payLeft _ _ _ qq611 _ qq766)
     have qq768 := HeckeWeil.Money.payLeft _ _ _ qq763 _ (HeckeWeil.Money.payLeft _ _ _ qq697 _ qq767)
     have qq769 := HeckeWeil.Money.payLeaf 0 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
     have qq770 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq769
     have qq771 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq770
     have qq772 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq771
     have qq773 := HeckeWeil.Money.payRight _ _ _ qq761 _ (HeckeWeil.Money.payRight _ _ _ qq666 _ qq772)
     have qq775 := HeckeWeil.Money.payRight _ _ _ qq647 _ (@HeckeWeil.Money.payLeft 20480000 _ qq589 qq665 qq95 (@HeckeWeil.Money.payLeft 20480000 _ _ qq588 qq95 (@HeckeWeil.Money.payLeaf 0 20480000 qq95)))
     have qq776 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq775
     let qq777 := HeckeWeil.Money.scale 0 qq95
     let qq778 := qq777 + qq588 + qq665
     have qq779 := HeckeWeil.Money.payLeft _ _ _ qq778 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq585 qq97 (@HeckeWeil.Money.payRight 20480000 _ qq586 qq639 qq97 (@HeckeWeil.Money.payLeaf 0 20480000 qq97)))
     have qq780 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq779
     have qq781 := HeckeWeil.Money.payLeft _ _ _ qq696 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq577 qq81 (@HeckeWeil.Money.payLeft 20480000 _ _ qq621 qq81 (@HeckeWeil.Money.payLeaf 61440000 20480000 qq81)))
     let qq782 := qq585 + (qq639 + qq586)
     have qq783 := HeckeWeil.Money.payLeft _ _ _ (qq782 + qq778 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq781)
     have qq784 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq761 _ qq780) qq783
     have qq786 := HeckeWeil.Money.payRight _ _ _ qq782 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq665 qq92 (@HeckeWeil.Money.payRight 20480000 _ qq588 qq777 qq92 (@HeckeWeil.Money.payLeaf 0 20480000 qq92)))
     have qq787 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq786
     let qq788 := HeckeWeil.Money.scale 81920000 qq81 + qq621
     let qq789 := qq760 + (qq577 + qq788 + qq696)
     have qq790 := HeckeWeil.Money.payLeft _ _ _ (qq777 + HeckeWeil.Money.scale 0 qq92 + qq665) _ (@HeckeWeil.Money.payRight 20480000 _ _ qq585 qq94 (@HeckeWeil.Money.payLeft 20480000 qq639 _ qq586 qq94
       (@HeckeWeil.Money.payLeaf 0 20480000 qq94)))
     have qq791 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq790
     have qq792 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq92) _ (HeckeWeil.Money.payLeaf 0 20480000 qq95)
     have qq793 := HeckeWeil.Money.payRight _ _ _ qq587 _ (HeckeWeil.Money.payLeft _ _ _ qq665 _ qq792)
     have qq794 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ qq793
     have qq795 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq789 _ qq791) (HeckeWeil.Money.payRight _ _ _ qq789 _ qq794)
     have qq798 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 qq91)
     have qq799 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 qq95 + HeckeWeil.Money.scale 0 qq92) _ qq798
     have qq800 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq587 _ qq799)
     have qq801 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq91) _ qq658
     have qq802 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 qq95 + HeckeWeil.Money.scale 0 qq92) _ qq801
     have qq803 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq587 _ qq802)
     have qq804 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 qq95) _ (HeckeWeil.Money.payLeaf 0 20480000 qq92)
     have qq805 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq91 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))) _ qq804
     have qq806 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq587 _ qq805)
     have qq807 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq789 _ qq803) (HeckeWeil.Money.payRight _ _ _ qq789 _ qq806)
     have qq809 := HeckeWeil.Money.payRight _ _ _ qq760 _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq696 qq83 (@HeckeWeil.Money.payLeft 40960000 qq151 qq577 qq788 qq83 (@HeckeWeil.Money.payLeaf 20480000 40960000 qq83)))
     let qq810 := qq587 + (qq589 + (HeckeWeil.Money.scale 0 qq91 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 5 0))))
     let qq811 := qq810 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have qq812 := HeckeWeil.Money.payRight _ _ _ qq572 _ (HeckeWeil.Money.payLeaf 0 40960000 qq84)
     have qq813 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30300553480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1)) _ qq812
     have qq814 := HeckeWeil.Money.payLeft _ _ _ (qq151 + qq788 + qq696) _ (HeckeWeil.Money.payRight _ _ _ qq594 _ qq813)
     have qq815 := HeckeWeil.Money.payLeft _ _ _ qq696 _ (@HeckeWeil.Money.payRight 40960000 qq788 _ qq151 qq81 (@HeckeWeil.Money.payLeft 40960000 _ _ qq621 qq81 (@HeckeWeil.Money.payLeaf 81920000 40960000 qq81)))
     let qq816 := HeckeWeil.Money.scale 30300553480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq573
     let qq817 := qq594 + qq816
     have qq818 := HeckeWeil.Money.payLeft _ _ _ qq811 _ (HeckeWeil.Money.payRight _ _ _ qq817 _ qq815)
     have qq819 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq811 _ qq814) qq818
     have qq821 := HeckeWeil.Money.payLeft _ _ _ qq696 _ (@HeckeWeil.Money.payRight 61440000 qq578 _ qq151 qq81 (@HeckeWeil.Money.payLeft 61440000 _ _ _ qq81 (@HeckeWeil.Money.payLeaf 61440000 61440000 qq81)))
     have qq822 := HeckeWeil.Money.payLeft _ _ _ qq811 _ (HeckeWeil.Money.payRight _ _ _ qq817 _ qq821)
     have qq823 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 qq81) _ (HeckeWeil.Money.payLeaf 61440000 61440000 qq82)
     have qq824 := HeckeWeil.Money.payLeft _ _ _ qq696 _ (HeckeWeil.Money.payRight _ _ _ qq151 _ qq823)
     have qq825 := HeckeWeil.Money.payLeft _ _ _ qq811 _ (HeckeWeil.Money.payRight _ _ _ qq817 _ qq824)
     let qq826 := qq151 + qq578
     have qq827 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 qq79) _ (HeckeWeil.Money.payLeaf 61440000 61440000 qq80)
     have qq828 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0)) + HeckeWeil.Money.scale 81920000000 qq100) _ qq827
     have qq829 := HeckeWeil.Money.payRight _ _ _ qq817 _ (HeckeWeil.Money.payRight _ _ _ qq826 _ qq828)
     have qq831 := HeckeWeil.Money.payRight _ _ _ qq826 _ (@HeckeWeil.Money.payRight 61440000 qq581 _ qq580 _ (@HeckeWeil.Money.payLeft 61440000 _ _ _ _ (@HeckeWeil.Money.payLeaf 61440000 61440000 _)))
     have qq832 := HeckeWeil.Money.payLeft _ _ _ qq811 _ (HeckeWeil.Money.payRight _ _ _ qq817 _ qq831)
     have qq833 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq832 (HeckeWeil.Money.payLeft _ _ _ qq811 _ qq829)
     have qq834 := HeckeWeil.Money.payRight _ _ _ qq826 _ (@HeckeWeil.Money.payLeft 61440000 qq580 _ qq581 qq79 (@HeckeWeil.Money.payRight 61440000 _ _ qq579 qq79 (@HeckeWeil.Money.payLeaf 61440000 61440000 qq79)))
     have qq835 := HeckeWeil.Money.payLeft _ _ _ qq811 _ (HeckeWeil.Money.payRight _ _ _ qq817 _ qq834)
     let qq838 := qq579 + HeckeWeil.Money.scale 122880000 qq79 + qq581
     let qq839 := qq826 + qq838
     have qq840 := HeckeWeil.Money.payLeft _ _ _ qq839 _ (@HeckeWeil.Money.payLeft 21002165298268 _ qq594 qq816 _ (@HeckeWeil.Money.payLeft 21002165298268 _ _ qq593 _ (@HeckeWeil.Money.payLeaf 0 21002165298268 _)))
     let qq841 := HeckeWeil.Money.scale 0 1 + qq593
     let qq842 := qq841 + qq816 + qq839 + qq811
     have qq843 := HeckeWeil.Money.payScale 3030178228 6931 qq842 (qq817 + qq839 + qq811) 1 (HeckeWeil.Money.payLeft _ _ _ qq811 _ qq840)
     have qq844 := HeckeWeil.Money.payLeaf 30300553480000 30301782280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq845 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200000 (Real.log 1)) _ qq844
     have qq846 := HeckeWeil.Money.payRight _ _ _ qq841 _ (HeckeWeil.Money.payLeft _ _ _ qq573 _ qq845)
     have qq847 := HeckeWeil.Money.payLeft _ _ _ qq811 _ (HeckeWeil.Money.payLeft _ _ _ qq839 _ qq846)
     let qq848 := qq841 + (HeckeWeil.Money.scale 60602335760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq573) + qq839 + qq811
     have qq849 := HeckeWeil.Money.payScale 3030178228 10000 qq842 qq848 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq847
     have qq851 := HeckeWeil.Money.payLeaf 30304924770000 30297410990000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq852 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200000 (Real.log 1)) _ qq851
     have qq853 := HeckeWeil.Money.payRight _ _ _ qq841 _ (HeckeWeil.Money.payLeft _ _ _ qq573 _ qq852)
     have qq854 := HeckeWeil.Money.payLeft _ _ _ qq811 _ (HeckeWeil.Money.payLeft _ _ _ qq839 _ qq853)
     let qq855 := HeckeWeil.Money.scale 30304924770000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq573
     let qq856 := qq841 + qq855 + qq839 + qq811
     have qq857 := HeckeWeil.Money.payScale 3029741099 10000 qq856 qq848 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq854
     have qq858 := HeckeWeil.Money.payLeft _ _ _ qq593 _ (HeckeWeil.Money.payLeaf 0 21002165298268 1)
     have qq859 := HeckeWeil.Money.payLeft _ _ _ qq839 _ (HeckeWeil.Money.payLeft _ _ _ qq855 _ qq858)
     let qq860 := qq594 + qq855 + qq839 + qq811
     have qq861 := HeckeWeil.Money.payScale 3029741099 6932 qq856 qq860 1 (HeckeWeil.Money.payLeft _ _ _ qq811 _ qq859)
     have qq863 := HeckeWeil.Money.payLeaf 30301929120000 2995650000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq864 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200000 (Real.log 1)) _ qq863
     have qq865 := HeckeWeil.Money.payRight _ _ _ qq594 _ (HeckeWeil.Money.payLeft _ _ _ qq573 _ qq864)
     have qq866 := HeckeWeil.Money.payLeft _ _ _ qq811 _ (HeckeWeil.Money.payLeft _ _ _ qq839 _ qq865)
     let qq867 := qq594 + (HeckeWeil.Money.scale 30301929120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq573) + qq839
     let qq868 := qq867 + qq811
     have qq869 := HeckeWeil.Money.payScale 315000 9510 qq868 qq860 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq866
     have qq870 := HeckeWeil.Money.payLeaf 0 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq871 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ qq870
     have qq872 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq871
     have qq873 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ qq872
     have qq874 := HeckeWeil.Money.payRight _ _ _ qq867 _ (HeckeWeil.Money.payRight _ _ _ qq810 _ qq873)
     let qq875 := qq810 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     let qq876 := qq867 + qq875
     have qq877 := HeckeWeil.Money.payScale 315000 4096 qq868 qq876 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) qq874
     have qq880 := HeckeWeil.Money.payLeaf 30301864200000 64920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq881 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200000 (Real.log 1)) _ qq880
     have qq882 := HeckeWeil.Money.payRight _ _ _ qq594 _ (HeckeWeil.Money.payLeft _ _ _ qq573 _ qq881)
     have qq883 := HeckeWeil.Money.payLeft _ _ _ qq875 _ (HeckeWeil.Money.payLeft _ _ _ qq839 _ qq882)
     let qq884 := HeckeWeil.Money.scale 30301864200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq573
     let qq885 := qq594 + qq884 + qq839
     let qq886 := qq885 + qq875
     have qq887 := HeckeWeil.Money.payScale 10000 6492 qq886 qq876 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq883
     have qq888 := HeckeWeil.Money.payLeaf 20480000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have qq889 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ qq888
     have qq890 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ qq889
     have qq891 := HeckeWeil.Money.payRight _ _ _ qq885 _ (HeckeWeil.Money.payRight _ _ _ qq810 _ qq890)
     let qq892 := qq810 + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have qq893 := HeckeWeil.Money.payScale 10000 4096 qq886 (qq885 + qq892) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) qq891
     let qq896 := qq596 + qq884
     have qq897 := HeckeWeil.Money.payRight _ _ _ qq896 _ (@HeckeWeil.Money.payLeft 20480000 _ qq826 qq838 qq83 (@HeckeWeil.Money.payLeft 20480000 _ qq151 qq578 qq83 (@HeckeWeil.Money.payLeaf 0 20480000 qq83)))
     have qq898 := HeckeWeil.Money.payLeaf 30301864200000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq899 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200000 (Real.log 1)) _ qq898
     have qq900 := HeckeWeil.Money.payRight _ _ _ qq596 _ (HeckeWeil.Money.payLeft _ _ _ qq573 _ qq899)
     let qq901 := HeckeWeil.Money.scale 0 qq83 + qq578
     let qq902 := qq901 + qq838
     have qq903 := HeckeWeil.Money.payLeft _ _ _ qq892 _ (HeckeWeil.Money.payLeft _ _ _ qq902 _ qq900)
     let qq904 := qq596 + (HeckeWeil.Money.scale 30301884680000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 307200000 (Real.log 1) + qq573)
     let qq905 := qq904 + qq902
     have qq906 := HeckeWeil.Money.payScale 20480000 1 (qq896 + qq902 + qq892) (qq905 + qq892) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq903
     have qq907 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 245760000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1290240000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (@HeckeWeil.Money.payRight 20480000 _ qq591 qq587 qq91 (@HeckeWeil.Money.payRight 20480000 _ _ qq589 qq91
       (@HeckeWeil.Money.payLeft 20480000 _ qq590 _ qq91 (HeckeWeil.Money.payLeaf 0 20480000 qq91))))
     have qq908 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq906 (HeckeWeil.Money.payRight _ _ _ qq905 _ qq907)
     have qq914 := fun (qq909 : qq105 < qq83) (qq910 : 0 < qq66) => have qq913 := (fun (qq911 : qq66 ≤ qq540) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq66 qq83 (HeckeWeil.Money.Bridge.right qq66) _ qq540 qq105
       (@HeckeWeil.Money.Bridge.dyadic _ qq78 qq79 (@HeckeWeil.Money.Bridge.right qq78) 1) qq910 qq911) qq909 :); (HeckeWeil.Money.refuteLe _ _ qq913 :)
     have qq918 := HeckeWeil.Money.payLeaf 30301823240000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq919 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200000 (Real.log 1)) _ qq918
     have qq920 := HeckeWeil.Money.payRight _ _ _ qq596 _ (HeckeWeil.Money.payLeft _ _ _ qq573 _ qq919)
     let qq921 := qq901 + qq582
     have qq922 := HeckeWeil.Money.payLeft _ _ _ qq592 _ (HeckeWeil.Money.payLeft _ _ _ qq921 _ qq920)
     have qq923 := HeckeWeil.Money.payScale 61440000 1 (qq597 + qq921 + qq592) (qq904 + qq921 + qq592) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq922
     have qq924 := HeckeWeil.Money.payRight _ _ _ qq901 _ (@HeckeWeil.Money.payLeft 61440000 qq580 _ qq581 qq79 (@HeckeWeil.Money.payRight 61440000 _ _ qq579 qq79 (@HeckeWeil.Money.payLeaf 61440000 61440000 qq79)))
     have qq925 := HeckeWeil.Money.payLeft _ _ _ qq592 _ (HeckeWeil.Money.payRight _ _ _ qq904 _ qq924)
     have qq926 := HeckeWeil.Money.payRight _ _ _ qq597 _ (@HeckeWeil.Money.payLeft 61440000 qq901 _ qq582 qq83 (@HeckeWeil.Money.payLeft 61440000 _ qq577 qq578 qq83 (@HeckeWeil.Money.payLeaf 0 61440000 qq83)))
     have qq932 := fun (qq539 : qq99 = qq99 → qq66 < qq99 → qq540 < qq66 → qq66 ≤ qq541) (qq542 : qq79 = Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) + qq80) (qq543 : qq80 = qq81 + qq82) (qq544 : 0 < qq54)
       (qq545 : qq83 = qq84 + qq81) (qq546 : 0 < qq66) (qq547 : qq91 = qq93) (qq548 : qq92 = qq96) (qq549 : qq95 = qq98) (qq550 : HeckeWeil.Money.scale 6492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096
       (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) (qq551 : HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (qq552 : Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1) (qq553 : Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (qq554 : Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) (qq555 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq556 : Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0)) (qq557 : Real.log (HeckeWeil.Money.NormLemma.qp 2999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) (qq558 : Real.log (HeckeWeil.Money.NormLemma.qp 5 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
       (qq559 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq560 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (qq561 : Real.log 1 = 0) (qq562 : qq66 < qq99) (qq563 : qq99 = qq99) (qq564 : qq97 = HeckeWeil.Money.scale 2000 qq100) (qq565 : qq94 = -qq101) (qq566 : qq101 = HeckeWeil.Money.scale 4000 qq100) (qq567 : qq100 = qq74)
       (qq568 : qq82 = qq103) (qq569 : qq84 = qq104) (qq570 : qq73 = qq74) => have qq604 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq598 qq603 (HeckeWeil.Money.weakenEq _ _ qq570) :); have qq615 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq592 _ qq606) qq614 (HeckeWeil.Money.weakenEq _ _ qq569) :); have qq618 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 61440000 2 _ _ qq102
       (HeckeWeil.Money.payLeft _ _ _ qq592 _ qq610)) qq617 (HeckeWeil.Money.flipEq _ _ qq568) :); have qq619 := (HeckeWeil.Money.stepLL _ _ _ qq604 (HeckeWeil.Money.stepLL _ _ _ qq615 qq618) :);
       have qq628 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq625 qq627 (HeckeWeil.Money.flipEq _ _ qq567) :); have qq636 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq634 (HeckeWeil.Money.payRight _ _ _ qq633 _ qq635)
       (HeckeWeil.Money.flipEq _ _ qq566) :); have qq643 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq633 _ qq638) qq642 (@HeckeWeil.Money.weakenEq qq94 _ qq565) :);
       have qq651 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq633 _ qq645) qq650 (HeckeWeil.Money.weakenEq _ _ qq564) :); have qq652 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq628 qq636)
       (HeckeWeil.Money.stepLL _ _ _ qq643 qq651) :); have qq657 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 307200000 _) qq656 (HeckeWeil.Money.flipEq _ _ qq561) :); have qq676 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq661 _ qq660) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq671 qq675) (@HeckeWeil.Money.weakenEq _ _ qq558) :); have qq690 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq682 qq687) qq689 (@HeckeWeil.Money.flipEq _ _ qq557) :); have qq691 := (HeckeWeil.Money.stepLL _ _ _ qq657 (HeckeWeil.Money.stepLL _ _ _ qq676 qq690) :);
       have qq710 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq700 qq705) qq709 (@HeckeWeil.Money.flipEq _ _ qq556) :); have qq722 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq717 qq721) (@HeckeWeil.Money.payRight 61440000 qq714 _ qq716 _ (@HeckeWeil.Money.payRight 61440000 _ _ qq666 _ (@HeckeWeil.Money.payRight 61440000 _ _ _ _ qq703)))
       (@HeckeWeil.Money.flipEq _ _ qq555) :); have qq738 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq728 qq733) qq737 (@HeckeWeil.Money.flipEq _ _ qq554) :); have qq753 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq744 qq749) qq752 (@HeckeWeil.Money.flipEq _ _ qq553) :); have qq754 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq710 qq722) (HeckeWeil.Money.stepLL _ _ _ qq738 qq753) :);
       have qq755 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq619 qq652) (HeckeWeil.Money.stepLL _ _ _ qq691 qq754) :); have qq774 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq764 qq768) qq773 (@HeckeWeil.Money.flipEq _ _ qq552) :); have qq785 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq761 _ qq776) qq784
       (HeckeWeil.Money.weakenEq _ _ qq549) :); have qq796 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq789 _ qq787) qq795 (HeckeWeil.Money.weakenEq _ _ qq548) :); have qq797 := (HeckeWeil.Money.stepLL _ _ _ qq774
       (HeckeWeil.Money.stepLL _ _ _ qq785 qq796) :); have qq808 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq789 _ qq800) qq807 (HeckeWeil.Money.weakenEq _ _ qq547) :);
       have qq820 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq811 _ qq809) qq819 (@HeckeWeil.Money.weakenEq qq83 _ qq545) :); have qq830 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq822 qq825) (HeckeWeil.Money.payLeft _ _ _ qq811 _ qq829) (@HeckeWeil.Money.flipEq qq80 _ qq543) :); have qq836 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq833 qq835
       (@HeckeWeil.Money.flipEq qq79 _ qq542) :); have qq837 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq808 qq820) (HeckeWeil.Money.stepLL _ _ _ qq830 qq836) :);
       have qq850 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq843 qq849 qq560 :); have qq862 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq857 qq861 qq559 :); have qq878 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq869 qq877 qq551 :);
       have qq879 := (HeckeWeil.Money.stepTT _ _ _ qq850 (HeckeWeil.Money.stepTL _ _ _ qq862 qq878) :); have qq894 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq887 qq893 qq550 :); have qq895 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 40960000000 _) (@HeckeWeil.Money.payLeft 40960000000 qq885 _ qq892 qq54 (@HeckeWeil.Money.payLeft 40960000000 _ _ qq839 qq54 (@HeckeWeil.Money.payLeft 40960000000 qq594 qq596 qq884 qq54 qq576))) qq544 :);
       have qq931 := (fun (qq571 : qq105 < qq83) => have qq915 := (qq539 qq563 qq562 (HeckeWeil.Money.protectCut _ qq914 qq571 qq546) :); have qq916 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq66) _ qq541 _
       (@HeckeWeil.Money.Bridge.dyadic _ qq90 qq91 (@HeckeWeil.Money.Bridge.right qq90) 1) qq546 qq915 :); have qq917 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq892 _ qq897) qq908 qq916 :);
       have qq927 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq923 qq925) (HeckeWeil.Money.payLeft _ _ _ qq592 _ qq926) qq571 :); have qq928 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ qq894 qq895) (HeckeWeil.Money.stepLT _ _ _ qq917 qq927) :); have qq929 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq797 qq837) (HeckeWeil.Money.stepTT _ _ _ qq879 qq928) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq755 qq929) :) :); (HeckeWeil.Money.refuteLt _ _ qq931 :)
     have qq937 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq99 + HeckeWeil.Money.scale 2 qq66) _ (@HeckeWeil.Money.payLeft 2 qq540 _ qq541 qq78 (@HeckeWeil.Money.payLeaf 2 2 qq78))
     have qq938 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq78) _ (HeckeWeil.Money.payLeaf 2 2 qq90)
     have qq939 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq99 + HeckeWeil.Money.scale 2 qq66) _ qq938
     let qq941 := HeckeWeil.Money.scale 4 qq90
     have qq942 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq99) _ (HeckeWeil.Money.payLeaf 0 2 qq66)
     have qq943 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq78 + qq941) _ qq942
     have qq944 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq66) _ (HeckeWeil.Money.payLeaf 0 2 qq99)
     have qq945 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq78 + qq941) _ qq944
     let qq947 := qq540 + qq941
     let qq948 := HeckeWeil.Money.scale 2 qq99
     let qq949 := qq948 + HeckeWeil.Money.scale 0 qq66
     have qq950 := HeckeWeil.Money.payScale 1 2 (qq947 + qq949) (HeckeWeil.Money.scale 4 qq78 + qq941 + qq949) qq78 (@HeckeWeil.Money.payLeft 2 _ _ _ qq78 (@HeckeWeil.Money.payLeft 2 qq540 _ qq941 qq78 (@HeckeWeil.Money.payLeaf 2 2 qq78)))
     have qq955 := fun (qq933 : qq99 = qq99) (qq934 : qq66 < qq99) (qq935 : qq540 < qq66) => have qq940 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq99 (@HeckeWeil.Money.payLeft 2 _ _ _ qq99
       (@HeckeWeil.Money.payLeaf 0 2 qq99))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq937 qq939) (HeckeWeil.Money.weakenEq _ _ qq933) :); have qq946 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq943 qq945 qq934 :);
       have qq951 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq950 (@HeckeWeil.Money.payRight 1 qq949 _ qq947 qq66 (@HeckeWeil.Money.payRight 1 _ _ qq948 qq66 (@HeckeWeil.Money.payLeaf 0 1 qq66))) qq935 :); have qq954 := (fun
       (qq936 : qq541 < qq66) => have qq952 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq90 (@HeckeWeil.Money.payLeft 2 _ qq947 _ qq90 (@HeckeWeil.Money.payRight 2 qq541 qq941 qq540 qq90
       (HeckeWeil.Money.payLeaf 2 2 qq90)))) (@HeckeWeil.Money.payRight 1 _ _ _ qq66 (@HeckeWeil.Money.payRight 1 _ _ qq948 qq66 (@HeckeWeil.Money.payLeaf 1 1 qq66))) qq936 :); have qq953 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ qq940 qq946) (HeckeWeil.Money.stepTT _ _ _ qq951 qq952) :); (HeckeWeil.Money.crash _ qq953 :) :); (HeckeWeil.Money.refuteLt _ _ qq954 :)
     have qq956 := HeckeWeil.Money.protectCut _ qq932 (HeckeWeil.Money.protectCut _ qq955)
     have qq957 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ qq45 qq50)
     have qq958 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq86) (HeckeWeil.Money.DB.evenPos _ 4000 qq957)
     have qq959 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2000 qq957) (scale_pos q)
     have qq960 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 5 0 qq89) (HeckeWeil.Money.DB.mulPP _ _ qq958 qq959)
     have qq961 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq958 qq959)
     have qq962 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ qq49 (r_eq u))
     have qq963 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ qq45 qq50) qq962
     have qq964 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
     have qq965 := HeckeWeil.Money.LogConst.powBound 1 2 6492 4096 rfl
     have qq966 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
     have qq967 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
     have qq968 := HeckeWeil.Money.LogConst.splitLog 152587890624 3124 3 4 rfl
     have qq969 := HeckeWeil.Money.LogConst.splitLog 476837158203124 152587890624 1 3124 rfl
     have qq970 := HeckeWeil.Money.LogConst.splitLog 2097151 1 21 0 rfl
     have qq971 := HeckeWeil.Money.LogConst.splitLog 999999999999999999999 476837158203124 1 2097151 rfl
     have qq972 := HeckeWeil.Money.LogConst.splitLog 2999999999999999999999 2 1 999999999999999999999 rfl
     have qq973 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq9) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have qq974 := HeckeWeil.Money.NormLemma.ticomm qq9 (HeckeWeil.Money.NormLemma.qp 99 0)
     have qq975 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq973 qq974) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have qq976 := HeckeWeil.Money.NormLemma.tr _ _ _ qq975 (HeckeWeil.Money.NormLemma.rpnat qq54 1)
     have qq977 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq9 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) qq976
     have qq978 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 5) qq977
     have qq979 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have qq980 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
     have qq981 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
     have qq982 := HeckeWeil.Money.NormLemma.tr _ _ _ qq979 (HeckeWeil.Money.NormLemma.tr _ _ _ qq980 qq981)
     have qq983 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq982
     have qq984 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq983
     have qq985 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
     have qq986 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq984 qq985)
     have qq987 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) qq986
     have qq988 := HeckeWeil.Money.NormLemma.qp_mul 4 0 99999999999999999999 0 499999999999999999999 0 rfl
     have qq989 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq987 qq988) (HeckeWeil.Money.NormLemma.rr qq4)
     have qq990 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq978 qq989
     have qq991 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq76 _)
       (@HeckeWeil.Money.NormLemma.tiass _ qq4 qq76))) (@HeckeWeil.Money.NormLemma.tr _ _ qq78 (@HeckeWeil.Money.NormLemma.tiass' _ _ qq77) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq77 qq77
       (@HeckeWeil.Money.NormLemma.qp_mul 5 0 499999999999999999999 0 2999999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr qq77)))
     have qq992 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ qq76 _) qq991
     have qq993 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq8) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have qq994 := HeckeWeil.Money.NormLemma.tr _ _ _ qq993 (HeckeWeil.Money.NormLemma.rpnat qq8 99)
     have qq995 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq8 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) qq994
     have qq996 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq995 (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have qq997 := HeckeWeil.Money.NormLemma.tr _ _ _ qq996 (HeckeWeil.Money.NormLemma.rpnat qq85 1999)
     have qq998 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2000))) :) _ (HeckeWeil.Money.Translate.rpowN (P u) A) qq997
     have qq999 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 5) qq998
     have qq1000 := HeckeWeil.Money.Translate.rdiv qq4 (P u ^ (2 * A) :)
     have qq1001 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have qq1002 := HeckeWeil.Money.NormLemma.qp_mul 1 0 1999 0 3999 0 rfl
     have qq1003 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1001 qq1002)
     have qq1004 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq995 qq1003
     have qq1005 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1004 (HeckeWeil.Money.NormLemma.rpnat qq85 3999)
     have qq1006 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2) * A)) :) _ (HeckeWeil.Money.Translate.rpowN (P u) (2 * A)) qq1005
     have qq1007 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1006)
     have qq1008 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1007 (HeckeWeil.Money.NormLemma.ticomm qq4 qq87)
     have qq1009 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq999 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1000 qq1008)
     have qq1010 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 5 0)
     have qq1011 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ qq89 (@HeckeWeil.Money.NormLemma.tiass qq87 qq4 _) (@HeckeWeil.Money.NormLemma.co₂ _ qq87 qq87 _ qq88
       (@HeckeWeil.Money.NormLemma.rr qq87) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)))
     have qq1012 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1010 qq1011
     have qq1013 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) qq1012
     have qq1014 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq990 qq992) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1009 qq1013)
     have qq1015 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq9 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3) (@HeckeWeil.Money.NormLemma.tr _ _ qq60
       (@HeckeWeil.Money.NormLemma.co₂ _ _ qq54 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq973 qq974) (@HeckeWeil.Money.NormLemma.qp_nat 2)) (@HeckeWeil.Money.NormLemma.rpnat qq54 2))
     have qq1016 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq1015
     have qq1017 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1016 (HeckeWeil.Money.NormLemma.ticomm qq4 qq60)
     have qq1018 := HeckeWeil.Money.Translate.r_le qq5 _ _ _ qq1014 qq1017
     have qq1020 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq1024 := fun (qq1 : (¬qq5 ≤ qq4 * L u ^ 3 :)) => have qq1019 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq1018 qq1) :); have qq1021 := (HeckeWeil.Money.protectCut _ qq513
       (HeckeWeil.Money.protectCut _ qq538) qq956 (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq10 2) HeckeWeil.Money.DB.onePos qq21) qq51
       (HeckeWeil.Money.DB.mulLogP _ _ qq960) qq961 (HeckeWeil.Money.DB.mulLogP _ _ qq959) qq963 (HeckeWeil.Money.DB.rpLog _ _ _ qq43 qq44) (HeckeWeil.Money.relax _ _ (scale_pos q)) (@HeckeWeil.Money.DB.logPosLe _ qq6 (@Real.exp_pos _)
       (HeckeWeil.Money.Translate.yes _ _ qq28 (t_big u))) qq964 qq965 qq966 qq967 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl)
       (HeckeWeil.Money.LogConst.splitLog 3124 4 5 0 rfl) qq968 qq969 qq970 qq971 qq972 (HeckeWeil.Money.LogConst.splitLog 5 1 1 2 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (scale_pos q) qq1019
       (@Real.log_exp _) qq1020 (HeckeWeil.Money.NormLemma.rr qq99) (HeckeWeil.Money.DB.powLog qq85 2000) (Real.log_inv qq86) (HeckeWeil.Money.DB.powLog qq85 4000) (HeckeWeil.Money.DB.powLog qq8 100) (HeckeWeil.Money.DB.powLog qq54 2)
       (HeckeWeil.Money.DB.powLog qq54 3) (HeckeWeil.Money.DB.mulScale 99 0 qq9) :); have qq1022 := (HeckeWeil.Money.protectCut _ qq71 qq1021 (scale_pos q) :); have qq1023 := (HeckeWeil.Money.protectCut _ qq58
       (HeckeWeil.Money.protectCut _ qq64 qq1022) :); (HeckeWeil.Money.badPair _ _ qq52 qq1023 :)
     exact byContradiction qq1024)

end Activation
end OAI.NumberTheory.ShaFiniteness
