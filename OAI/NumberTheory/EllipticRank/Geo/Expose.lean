-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Stake
public import OAI.NumberTheory.EllipticRank.Geo.Fibers
public import OAI.NumberTheory.EllipticRank.Geo.Clarity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise

def Node.loc (x : Node p) (w : ℝ) := knots w x.grid

theorem Node.loc_bound (x : Node p) (i) {w} (hw : 0 < w) : |x.loc w i| ≤ w/2 :=
  knot_bound hw _

namespace Step

variable (f : Step p)

/-- Initial-segment mask on palette digit. -/
def clip (s : Board p) (k : ℕ) : Mask p :=
  fun x => x.s = s ∧ f.a.read x.tape < k

def flag (s : Board p) (k : ℕ) (w : ℝ) (T : f.r.Pass → Point p.e.d → Prop) : Mask p :=
  fun x => f.clip s k x ∧ T (f.pass x.tape) (x.loc w)

/-- Mask covering the amplified input. -/
def head := f.clip f.s f.r.good

/-- Input palette mask. -/
def input := f.clip f.s f.r.C

/-- Output palette mask. -/
def output := f.clip f.t f.r.R

/-- Retained input (for activation test). -/
def testX (σ : Design p) := f.flag f.s f.r.C 1 (f.r.keepX σ)

/-- Retained output. -/
def testZ (σ : Design p) := f.flag f.t f.r.R f.r.h (fun _ => f.r.keepZ σ)

/-- Good-domain failures. -/
def lost (S : Suite p) := f.flag f.s f.r.C 1 (fun a x => ¬ f.r.Good S a x)

open Finset
open scoped BigOperators

private theorem fin_head {k n : ℕ} (le : k ≤ n) :
    freq (fun i : Fin n => i.val < k) = k/(n:ℝ) := by
  let E : Fin k ≃ {i : Fin n // i.val < k} :=
    ⟨fun i => ⟨Fin.castLE le i,i.isLt⟩,
     fun i => ⟨i.val.val,i.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [freq,Fintype.expect_eq_sum_div_card,sum_yn_card,
    ←Fintype.card_congr E,Fintype.card_fin,Fintype.card_fin]

variable {s : Board p} {k n : ℕ}

theorem flag_stake (c : Cylinder s f.a n (pool f.s f.i)) (le : k ≤ n)
    (w : ℝ) (T : f.r.Pass → Point p.e.d → Prop) :
    stake (f.flag s k w T) = stake (scene s) * (k/(n:ℝ)) *
      (𝔼 a, freq fun g : Grid s => T a (knots w g)) := by
  rw [stake_freq s (X := f.flag s k w T) (fun _ h => h.1.1), mul_assoc]
  congr 1
  let e := (f.chart c).prodCongr (Equiv.refl (Phase p × Grid s))
  let Q := fun v : (f.r.Pass × Fin n) × Phase p × Grid s =>
    v.1.2.val < k ∧ T v.1.1 (knots w v.2.2)
  rw [freq_equiv e (Q := Q) (by
    rintro ⟨l,t,g⟩
    change (_ ∧ f.a.read l.val < k) ∧ _ ↔
      (f.chart c l).2.val < k ∧ T (f.chart c l).1 (knots w g)
    rw [chart_read,chart_pass]
    exact and_congr (and_iff_right rfl) Iff.rfl)]
  have prod (v : f.r.Pass × Fin n) :
      freq (fun y => Q (v,y)) =
      yn (v.2.val < k) * freq (fun g : Grid s => T v.1 (knots w g)) := by
    rw [freq_prod]
    unfold Q
    dsimp only
    rw [Fintype.expect_const]
    simp only [freq,yn_and,←mul_expect]
  rw [freq_prod]
  simp only [prod]
  rw [← univ_product_univ,expect_product,←fin_head le]
  simp only [← expect_mul,←mul_expect]
  rfl

theorem clip_stake (c : Cylinder s f.a n (pool f.s f.i)) (le : k ≤ n) :
    stake (f.clip s k) = stake (scene s) * (k/(n:ℝ)) := by
  have eq : f.clip s k = f.flag s k 0 (fun _ _ => True) := by funext x; simp [flag]
  rw [eq]
  simpa using f.flag_stake c le 0 (fun _ _ => True)

set_option maxHeartbeats 4000000 in
theorem input_stake : stake f.input ≤ (p.A:ℝ)/p.rows := by
  rw [input,f.clip_stake f.source f.r.C_fit]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := stake (scene f.s)
   let q3 : ℝ := Nat.cast (C (r f))
   let q4 : ℝ := Nat.cast (I (r f))
   let q5 : ℝ := Nat.cast (Stage.A p)
   let q6 : ℝ := Nat.cast (Stage.rows p)
   let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q9 := Rise.t (r f)
   let q10 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
   let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q11
   let q13 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q12) 1 RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q15 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q12
   have q16 := @RankCircuits.Cash.L.linkOne ℝ q8 RankCircuits.Cash.L.Rules.realLaw
   have q17 := @RankCircuits.Cash.Proof.ajs ℝ q8 q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q18 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl
   have q20 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q11
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   let q22 : ℝ := Nat.cast (Stage.e p).d
   let q23 := 100 * q22
   let q24 := q23⁻¹
   let q25 := RankCircuits.Cash.Proof.pre q22 1 RankCircuits.Cash.Proof.eps
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q25) rfl
   have q27 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 100) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q22) q26
   have q28 := RankCircuits.Cash.Proof.invOther _ _ _ _ q27 q27 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q24)
   have q29 := RankCircuits.Cash.L.linkGiven _ _ _ q28 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
   let q31 := RankCircuits.Cash.Proof.pre q24 1 RankCircuits.Cash.Proof.eps
   let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   have q33 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q8 q23)
   have q35 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
   have q36 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q8) q35
   have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q24) q36 (@RankCircuits.Cash.Proof.azr ℝ q8 q32)
   have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q25 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
   have q43 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q25)
   have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q8) (RankCircuits.Cash.Proof.normNeg _ _ _ q27 q42) q43
   have q46 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨100, 0, 0⟩) rfl
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q25) rfl
   have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps)
   have q51 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q50
   have q53 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
   have q54 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 100 100 q53
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q57 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 50 50 q53
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q60 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 25 25 q53
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q63 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 24 1 q53
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
   have q66 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 12 12 q53
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q69 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 6 q53
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)
   have q73 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q53
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)
   have q77 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q53
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
   let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)
   have q81 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q53
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
   let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
   have q85 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q84
   let q87 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
   let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87
   have q89 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q88
   have q90 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q91 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨16, 0, 0⟩) rfl
   have q92 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q53 rfl
   have q94 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨5, 0, 0⟩) rfl
   have q95 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q53 rfl
   have q97 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩)
     (⟨4, 0, 0⟩) rfl
   have q98 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q90 q90 q92 q92 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q53 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl))
     (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q90 q90 q92 q92 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q53 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q95 q95 q96 q97
   have q99 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q98 q90 q91 q92 q93 q94
   have q100 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨32, 0, 0⟩) rfl
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q53 rfl
   have q102 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩)
     (⟨10, 0, 0⟩) rfl
   have q103 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q99 q99 q100 q100 q101 q102
   have q104 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1024, 0, 0⟩) rfl
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q53 rfl
   have q106 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩)
     (⟨20, 0, 0⟩) rfl
   have q107 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q103 q103 q104 q104 q105 q106
   have q108 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1048576, 0, 0⟩) rfl
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q53 rfl
   have q110 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩)
     (⟨40, 0, 0⟩) rfl
   have q111 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q107 q107 q108 q108 q109 q110
   have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
   have q113 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q88 (RankCircuits.Cash.Proof.leaf
     ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q88 q112 (@RankCircuits.Cash.Proof.azl ℝ q8 q88)
   have q114 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1099511627776, 0, 0⟩) rfl
   have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q53 rfl
   have q116 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q114 q115 (RankCircuits.Cash.L.packD _ _ q18)
   have q117 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 1099511627775⟩) rfl
   have q118 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Nat.cast p.n)
   have q119 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 2)
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q53 rfl
   have q121 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q119 q120
   have q122 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q121 q96
   have q123 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.normNat ℝ q8 2) q93
   have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q123 q101
   have q125 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q105
   have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q125 q109
   have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
   have q128 := @RankCircuits.Cash.Proof.ajs ℝ q8 q88 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
   have q129 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q118 (RankCircuits.Cash.Proof.normNeg _ _ _ q126 q127) q128
   have q130 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q129 (Stage.lower p)
   have q131 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q112 q131 q35
   have q133 := RankCircuits.Cash.L.negD _ _ 5 q132 (RankCircuits.Cash.L.packD _ _ q130)
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q53 rfl
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q87) rfl
   have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q137 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q117 q136 q133
   have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q87 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
   have q140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q138 q139 q35
   have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q53 rfl
   have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q87) rfl
   have q143 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q88
   have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q141 q142 q143
   have q145 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q114 q144 (RankCircuits.Cash.L.negD _ _ _ q140 q137)
   have q146 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨40, 0, 0⟩) rfl
   have q147 := @RankCircuits.Cash.Proof.epsR ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q147 rfl
   let q149 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q88) 1 RankCircuits.Cash.Proof.eps
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q149) (@Eq.refl Bool true)
   let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149
   have q152 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q151
   have q153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q150 q152
   have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q149 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
   have q156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q154 q155 q35
   let q157 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ q149)
   have q158 := RankCircuits.Cash.L.negD _ _ _ q156 (@RankCircuits.Cash.L.topD ℝ q8 q157)
   have q159 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q146 q153 q158
   have q161 := fun (q86 : RankCircuits.Cash.L.D q88 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q89 q111 q113 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q86 q116 q145 q159 rfl
   have q162 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Stage.N p)
   have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q164 := @RankCircuits.Cash.Proof.aj ℝ q8 q88 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
   have q165 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q118 (RankCircuits.Cash.Proof.normNeg _ _ _ q162 q163) q164
   have q166 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q165 (Stage.cast_N p)
   have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q168 := @RankCircuits.Cash.Proof.left1 ℝ _ q88 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) q84 RankCircuits.Cash.Proof.z q88 q167
     (@RankCircuits.Cash.Proof.azr ℝ q8 q88)
   let q169 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q84) 1 RankCircuits.Cash.Proof.eps
   have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q171 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q170 (@RankCircuits.Cash.Proof.azl ℝ q8 q151)
   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q172 q173 q35
   let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169
   let q176 := RankCircuits.Cash.Proof.node q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149)
   have q177 := RankCircuits.Cash.L.negD _ _ _ q174 (@RankCircuits.Cash.L.topD ℝ q8 q176)
   have q179 := fun (q83 : RankCircuits.Cash.L.D q84 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q89 q85 q168 q171 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q161) q83 (RankCircuits.Cash.L.packD _ _ q166) q177 (@Eq.refl Bool true)
   have q181 := fun (q79 : RankCircuits.Cash.L.D q80 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q82 _ _ _ (RankCircuits.Cash.L.refute _ _ q179) (RankCircuits.Cash.L.refute _ _ q179) q79 rfl
   have q183 := fun (q75 : RankCircuits.Cash.L.D q76 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q78 _ _ _ (RankCircuits.Cash.L.refute _ _ q181) (RankCircuits.Cash.L.refute _ _ q179) q75 rfl
   have q185 := fun (q71 : RankCircuits.Cash.L.D q72 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q183) (RankCircuits.Cash.L.refute _ _ q183) q71 rfl
   have q187 := fun (q68 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _
     (RankCircuits.Cash.L.refute _ _ q185) (RankCircuits.Cash.L.refute _ _ q185) q68 rfl
   have q189 := fun (q65 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q67 _ _ _
     (RankCircuits.Cash.L.refute _ _ q187) (RankCircuits.Cash.L.refute _ _ q187) q65 rfl
   have q191 := fun (q62 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 25 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _
     (RankCircuits.Cash.L.refute _ _ q189) (RankCircuits.Cash.L.refute _ _ q179) q62 rfl
   have q193 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 50 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _
     (RankCircuits.Cash.L.refute _ _ q191) (RankCircuits.Cash.L.refute _ _ q191) q59 rfl
   have q195 := fun (q56 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 100 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _
     (RankCircuits.Cash.L.refute _ _ q193) (RankCircuits.Cash.L.refute _ _ q193) q56 rfl
   have q197 := fun (q52 : RankCircuits.Cash.L.D q50 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q195) (RankCircuits.Cash.L.refute _ _ q195) q52 rfl
   have q198 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q162) q82
   have q199 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q198 q162 q78
   have q200 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q199 q74
   have q201 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q200 q70
   have q202 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q201 q67
   have q203 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q202 q162 q64
   have q204 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q203 q61
   have q205 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q204 q58
   have q206 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q205 q55
   have q207 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q206 (@RankCircuits.Cash.Proof.normNeg ℝ _ q22 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q22) q48) (@RankCircuits.Cash.Proof.aj ℝ _ q50 _)
   have q208 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q207 (Stage.cast_d p)
   have q209 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Real.log q22)
   have q210 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q22) q209
   have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q212 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q211 (@RankCircuits.Cash.Proof.azr ℝ q8 q50)
   have q213 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (Real.log q22) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q214 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q50) 1 RankCircuits.Cash.Proof.eps)
   have q215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q213 (@RankCircuits.Cash.Proof.azr ℝ q8 q214)
   have q216 := @RankCircuits.Cash.L.topD ℝ q8 (RankCircuits.Cash.Proof.node q214 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q22) 1 RankCircuits.Cash.Proof.eps)))
   have q218 := fun (q49 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q51 q210 q212 q215 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q197) q49
     (RankCircuits.Cash.L.packD _ _ q208) q216 (@Eq.refl Bool true)
   have q219 := RankCircuits.Cash.L.negD _ _ _ q48 (RankCircuits.Cash.L.refute _ _ q218)
   have q220 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q46 q47 q219
   have q222 := fun (q41 : q23 ≤ 0) => have q45 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 q41 :); have q221 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q45) q220 :);
     (RankCircuits.Cash.L.botD _ q221 :)
   have q223 := fun (q30 : RankCircuits.Cash.L.D q32 6) => have q40 := (fun (q34 : 0 < q24) => have q38 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 q34 :); have q39 := (RankCircuits.Cash.L.intersect _ 1 _
     (RankCircuits.Cash.L.packD _ _ q38) q30 :); (RankCircuits.Cash.L.botD _ q39 :) :); (Or.elim (And.left (And.right q33)) q40 q222 :)
   have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q31) (@Eq.refl Bool true)
   have q225 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q24 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q32 q32 (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q24) q224
   have q226 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 q23) q225
   have q227 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q228 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q23) q32 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31) q226 q227
   have q229 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q9) q228 (@RankCircuits.Cash.Proof.ajs ℝ _ q11 _)
   have q230 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q229 (And.left (@t_rule p (r f)))
   have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q233 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31) q11 q32 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q231 q232 q35
   have q234 := RankCircuits.Cash.L.negD _ _ 5 q233 (RankCircuits.Cash.L.packD _ _ q230)
   have q235 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q227 q235 q35
   have q237 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q231 (@RankCircuits.Cash.Proof.azl ℝ q8 q11)
   let q238 := RankCircuits.Cash.Proof.pre (Real.log q23⁻¹) 1 RankCircuits.Cash.Proof.eps
   have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q238 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps)
   have q241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q239 (@RankCircuits.Cash.Proof.azr ℝ q8 q240)
   have q242 := @RankCircuits.Cash.L.topD ℝ q8 (RankCircuits.Cash.Proof.node q240 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q238))
   have q244 := fun (q19 : RankCircuits.Cash.L.D q11 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q20 q29 q237 q241 _ _ 5 _ q19 (RankCircuits.Cash.L.refute _ _ q223) (RankCircuits.Cash.L.negD _ _ 6 q236 q234) q242
     (@Eq.refl Bool true)
   have q246 := fun (q7 : RankCircuits.Cash.L.D q14 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q16 q17 (@RankCircuits.Cash.Proof.azr ℝ q8 q14) _ 1 _ _ (@RankCircuits.Cash.L.topD ℝ q8 q12) (RankCircuits.Cash.L.packD _ _ q18)
     (RankCircuits.Cash.L.refute _ _ q244) q7 rfl
   have q247 := @RankCircuits.Cash.L.unpackD ℝ q8 q14 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q246)
   have q248 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
   have q249 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q250 := @RankCircuits.Cash.Proof.azr ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q251 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q249 q250
   have q252 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q90 q251)
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q53 rfl
   have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q147 rfl
   have q255 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q254 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q256 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q248 q255 q252
   have q257 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q256
   have q258 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨24020248738570842879, 0, 199999999⟩) rfl
   have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24020248738570842879, 0, 199999999⟩) (⟨24020248738570842879, 0, 199999999⟩) q53 rfl
   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨24020248738570842879, 0, 199999999⟩) (⟨0, 346538932641, 1⟩) q147 rfl
   have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q260 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q262 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q257 q258 q261
   let q264 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   let q265 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q264
   let q266 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q265) 1 RankCircuits.Cash.Proof.eps
   let q267 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q266
   let q268 := RankCircuits.Cash.Proof.pre (Real.log q4⁻¹) 1 RankCircuits.Cash.Proof.eps
   let q269 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q268
   let q270 := q4⁻¹
   let q271 := RankCircuits.Cash.Proof.pre q270 1 RankCircuits.Cash.Proof.eps
   let q272 := RankCircuits.Cash.Proof.pre q3 1 q271
   let q273 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q272
   let q274 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q273) 1 RankCircuits.Cash.Proof.eps
   let q275 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q274
   let q276 := RankCircuits.Cash.Proof.node q267 (RankCircuits.Cash.Proof.node q269 q275)
   have q277 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q265
   have q278 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q273
   have q279 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q271)
   have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q279 rfl
   have q281 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Real.log q4⁻¹)
   have q282 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q4 q4 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q270)) q281
   have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q266 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q268 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q285 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q274)
   have q286 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q284 q285
   have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q283 q286 q285
   have q288 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q277 q282 q278 q280 (@RankCircuits.Cash.Proof.aj ℝ q8 q267 q269) q287
   let q291 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q292 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q291
   have q294 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q36 (@RankCircuits.Cash.Proof.azr ℝ q8 q265)
   have q295 := @RankCircuits.Cash.Rules.natNonneg ℝ q8 (C (r f))
   have q296 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q294 q295
   let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q271
   have q299 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q8 q4)
   have q301 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q270) q36 (@RankCircuits.Cash.Proof.azr ℝ q8 q298)
   let q306 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q306 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q308 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q307
   have q309 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q306)
   have q310 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q8) q308 q309
   have q312 := @RankCircuits.Cash.Rules.natNonneg ℝ q8 (I (r f))
   have q313 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q36 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q312
   have q314 := RankCircuits.Cash.L.negD _ _ 5 q307 (RankCircuits.Cash.L.packD _ _ q313)
   have q316 := fun (q305 : q4 < 0) => have q311 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q310 q305 :); have q315 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q311) q314 :);
     (RankCircuits.Cash.L.botD _ q315 :)
   have q317 := fun (q297 : RankCircuits.Cash.L.D q298 2) => have q304 := (fun (q300 : 0 ≤ q270) => have q302 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q301 q300 :);
     have q303 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q302) q297 :); (RankCircuits.Cash.L.botD _ q303 :) :); (Or.elim q299 q304 q316 :)
   have q319 := fun (q293 : RankCircuits.Cash.L.D q273 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q280 5 _ _ (RankCircuits.Cash.L.packD _ _ q296) (RankCircuits.Cash.L.refute _ _ q317) q293 rfl
   let q321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q272)
   have q322 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q321
   let q324 := q6⁻¹
   let q325 := RankCircuits.Cash.Proof.pre q324 1 RankCircuits.Cash.Proof.eps
   let q326 := RankCircuits.Cash.Proof.pre q5 1 q325
   let q327 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q326
   have q328 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q325)
   have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q328 rfl
   have q330 := @RankCircuits.Cash.Rules.natNonneg ℝ q8 (Stage.A p)
   have q331 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) q36 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q330
   let q333 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q325
   have q334 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q8 q6)
   have q336 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q324) q36 (@RankCircuits.Cash.Proof.azr ℝ q8 q333)
   let q341 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q341 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q343 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q342
   have q344 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q341)
   have q345 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q8) q343 q344
   have q347 := @RankCircuits.Cash.Rules.natNonneg ℝ q8 (Stage.rows p)
   have q348 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q36 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q347
   have q349 := RankCircuits.Cash.L.negD _ _ 5 q342 (RankCircuits.Cash.L.packD _ _ q348)
   have q351 := fun (q340 : q6 < 0) => have q346 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q345 q340 :); have q350 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q346) q349 :);
     (RankCircuits.Cash.L.botD _ q350 :)
   have q352 := fun (q332 : RankCircuits.Cash.L.D q333 2) => have q339 := (fun (q335 : 0 ≤ q324) => have q337 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q336 q335 :);
     have q338 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q337) q332 :); (RankCircuits.Cash.L.botD _ q338 :) :); (Or.elim q334 q339 q351 :)
   have q354 := fun (q323 : RankCircuits.Cash.L.D q327 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q329 5 _ _ (RankCircuits.Cash.L.packD _ _ q331) (RankCircuits.Cash.L.refute _ _ q352) q323 (@Eq.refl Bool true)
   have q355 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q270) q280
   have q356 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 q3 q4) q355
   have q357 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q272)
   have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q357 rfl
   have q359 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q356 q358
   have q360 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q326 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q361 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 q5 q6) (@RankCircuits.Cash.Proof.normMul ℝ _ q5 q324 _ q333 q327 (@RankCircuits.Cash.Proof.normAtom ℝ _ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q324) q329)
   have q362 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q359 (RankCircuits.Cash.Proof.normNeg _ _ _ q361 q360) (@RankCircuits.Cash.Proof.aj ℝ _ q321 _)
   have q364 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q327
   have q365 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q326 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q366 := @RankCircuits.Cash.Proof.left1 ℝ _ q321 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q326) q327 RankCircuits.Cash.Proof.z q321 q365 (@RankCircuits.Cash.Proof.azr ℝ q8 q321)
   let q367 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q327) 1 RankCircuits.Cash.Proof.eps
   have q368 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q367 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q369 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q321) 1 RankCircuits.Cash.Proof.eps
   let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q369
   have q371 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q368 (@RankCircuits.Cash.Proof.azl ℝ q8 q370)
   have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q367 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q369 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q374 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q372 q373 q35
   let q375 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q367
   let q376 := RankCircuits.Cash.Proof.node q375 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q369)
   have q377 := RankCircuits.Cash.L.negD _ _ _ q374 (@RankCircuits.Cash.L.topD ℝ q8 q376)
   have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q266 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q386 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q268 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q387 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q388 := @RankCircuits.Cash.Proof.both ℝ _ q269 q275 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q268) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q274) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q386 q387 q35
   have q389 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q385 q388 q35
   have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q266) rfl
   have q394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q268) (@Eq.refl Bool true)
   have q395 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q274) (@Eq.refl Bool true)
   let q396 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q268
   let q397 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q274
   have q398 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q394 q395 (@RankCircuits.Cash.Proof.aj ℝ q8 q396 q397)
   let q399 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q266
   have q400 := @RankCircuits.Cash.Proof.aj ℝ q8 q399 (RankCircuits.Cash.Proof.node q396 q397)
   have q401 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q393 q398 q400
   let q404 : ℝ := Nat.cast (R (r f))
   let q405 := (1 + q9) ^ 8
   let q406 := q405⁻¹
   let q407 := RankCircuits.Cash.Proof.pre q406 1 RankCircuits.Cash.Proof.eps
   let q408 := RankCircuits.Cash.Proof.pre q404 1 q407
   let q409 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q408
   let q410 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q409) 1 RankCircuits.Cash.Proof.eps
   let q411 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q410
   let q412 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q408
   let q413 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q412) 1 RankCircuits.Cash.Proof.eps
   let q414 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q413
   let q415 := RankCircuits.Cash.Proof.node q411 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q414)
   have q416 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q412
   have q417 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q409
   have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q408) rfl
   have q419 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q90 q416 q417 q418 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ q411 _ _ _ q411 (@RankCircuits.Cash.Proof.both ℝ _ _ q414 _ _ _ _ _ q249
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q413 _ _ (@Eq.refl Bool true)) q35) (@RankCircuits.Cash.Proof.azr ℝ _ q411))
   have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q408) rfl
   have q425 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q8 q4)
   let q432 := (Stage.e p).s
   have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q432 _ _ _ 2 1 q53) rfl
   have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q432 _ _ _ 1 1 q53) rfl
   have q435 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q432 _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q432)) q434
   have q436 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q435 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q432) q433
   have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q432 _ _ _ 3 3 q53) rfl
   have q438 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q436 q437
   have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q432 _ _ _ 6 6 q53) rfl
   have q440 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q438 q439
   have q441 := RankCircuits.Cash.Proof.preB q432 _ _ _ 12 12 q53
   have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q441 rfl
   have q443 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q440 q442
   have q444 := RankCircuits.Cash.Proof.preB q432 _ _ _ 24 24 q53
   have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q444 rfl
   have q446 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q443 q445
   have q447 := RankCircuits.Cash.Proof.preB q432 _ _ _ 48 48 q53
   have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q447 rfl
   have q449 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q446 q448
   have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q432 _ _ _ 96 1 q53) rfl
   have q451 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q449 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q432) q450
   have q452 := RankCircuits.Cash.Proof.preB q432 _ _ _ 97 97 q53
   have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q452 rfl
   have q454 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q451 q453
   have q455 := RankCircuits.Cash.Proof.preB q432 _ _ _ 194 1 q53
   have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q455 rfl
   have q457 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q432) q456
   have q458 := RankCircuits.Cash.Proof.preB q432 _ _ _ 195 195 q53
   have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q458 rfl
   have q460 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q457 q459
   have q461 := RankCircuits.Cash.Proof.preB q432 _ _ _ 390 390 q53
   have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q461 rfl
   have q463 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q460 q462
   have q464 := RankCircuits.Cash.Proof.preB q432 _ _ _ 780 1 q53
   have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q464 rfl
   have q466 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q463 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q432) q465
   have q467 := RankCircuits.Cash.Proof.preB q432 _ _ _ 781 781 q53
   have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q467 rfl
   have q469 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q466 q468
   have q470 := RankCircuits.Cash.Proof.preB q432 _ _ _ 1562 1562 q53
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q470 rfl
   have q472 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q469 q471
   have q473 := RankCircuits.Cash.Proof.preB q432 _ _ _ 3124 1 q53
   have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q473 rfl
   have q475 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q472 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q432) q474
   have q476 := RankCircuits.Cash.Proof.preB q432 _ _ _ 3125 3125 q53
   have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q476 rfl
   have q478 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q475 q477
   have q479 := RankCircuits.Cash.Proof.preB q432 _ _ _ 6250 6250 q53
   have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q479 rfl
   have q481 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q478 q480
   have q482 := RankCircuits.Cash.Proof.preB q432 _ _ _ 12500 12500 q53
   have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q482 rfl
   have q484 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q481 q483
   have q485 := RankCircuits.Cash.Proof.preB q432 _ _ _ 25000 25000 q53
   have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q485 rfl
   have q487 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q484 q486
   have q488 := RankCircuits.Cash.Proof.preB q432 _ _ _ 50000 50000 q53
   have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q488 rfl
   have q490 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q487 q489
   let q491 := q432 ^ 100000
   let q492 := q491⁻¹
   have q493 := RankCircuits.Cash.Proof.invOther _ _ _ _ q490 q490 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q492)
   have q494 := RankCircuits.Cash.L.linkGiven _ _ _ q493 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
   let q496 := RankCircuits.Cash.Proof.pre q492 1 RankCircuits.Cash.Proof.eps
   let q497 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q496
   have q498 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q8 q491)
   have q500 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q492) q36 (@RankCircuits.Cash.Proof.azr ℝ q8 q497)
   let q506 := RankCircuits.Cash.Proof.pre q432 100000 RankCircuits.Cash.Proof.eps
   have q507 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q506 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q508 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q506)
   have q509 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q8) (RankCircuits.Cash.Proof.normNeg _ _ _ q490 q507) q508
   have q532 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q432 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q432) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q8) q35) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
   have q534 := fun (q531 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q434 1 1 _
     (RankCircuits.Cash.L.packD _ _ q532) (RankCircuits.Cash.L.packD _ _ q532) q531 rfl
   have q536 := fun (q530 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q433 _ 1 _
     (RankCircuits.Cash.L.refute _ _ q534) (RankCircuits.Cash.L.packD _ _ q532) q530 rfl
   have q538 := fun (q529 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q437 _ _ _
     (RankCircuits.Cash.L.refute _ _ q536) (RankCircuits.Cash.L.refute _ _ q536) q529 rfl
   have q540 := fun (q528 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q439 _ _ _
     (RankCircuits.Cash.L.refute _ _ q538) (RankCircuits.Cash.L.refute _ _ q538) q528 rfl
   have q542 := fun (q527 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q442 _ _ _
     (RankCircuits.Cash.L.refute _ _ q540) (RankCircuits.Cash.L.refute _ _ q540) q527 rfl
   have q544 := fun (q526 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 48 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q445 _ _ _
     (RankCircuits.Cash.L.refute _ _ q542) (RankCircuits.Cash.L.refute _ _ q542) q526 rfl
   have q546 := fun (q525 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 96 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q448 _ _ _
     (RankCircuits.Cash.L.refute _ _ q544) (RankCircuits.Cash.L.refute _ _ q544) q525 rfl
   have q548 := fun (q524 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 97 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q450 _ 1 _
     (RankCircuits.Cash.L.refute _ _ q546) (RankCircuits.Cash.L.packD _ _ q532) q524 rfl
   have q550 := fun (q523 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 194 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q453 _ _ _
     (RankCircuits.Cash.L.refute _ _ q548) (RankCircuits.Cash.L.refute _ _ q548) q523 rfl
   have q552 := fun (q522 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 195 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q456 _ 1 _
     (RankCircuits.Cash.L.refute _ _ q550) (RankCircuits.Cash.L.packD _ _ q532) q522 rfl
   have q554 := fun (q521 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 390 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q459 _ _ _
     (RankCircuits.Cash.L.refute _ _ q552) (RankCircuits.Cash.L.refute _ _ q552) q521 rfl
   have q556 := fun (q520 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 780 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q462 _ _ _
     (RankCircuits.Cash.L.refute _ _ q554) (RankCircuits.Cash.L.refute _ _ q554) q520 rfl
   have q558 := fun (q519 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 781 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q465 _ 1 _
     (RankCircuits.Cash.L.refute _ _ q556) (RankCircuits.Cash.L.packD _ _ q532) q519 rfl
   have q560 := fun (q518 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 1562 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q468 _ _ _
     (RankCircuits.Cash.L.refute _ _ q558) (RankCircuits.Cash.L.refute _ _ q558) q518 rfl
   have q562 := fun (q517 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 3124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q471 _ _ _
     (RankCircuits.Cash.L.refute _ _ q560) (RankCircuits.Cash.L.refute _ _ q560) q517 rfl
   have q564 := fun (q516 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 3125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q474 _ 1 _
     (RankCircuits.Cash.L.refute _ _ q562) (RankCircuits.Cash.L.packD _ _ q532) q516 rfl
   have q566 := fun (q515 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 6250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q477 _ _ _
     (RankCircuits.Cash.L.refute _ _ q564) (RankCircuits.Cash.L.refute _ _ q564) q515 rfl
   have q568 := fun (q514 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 12500 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q480 _ _ _
     (RankCircuits.Cash.L.refute _ _ q566) (RankCircuits.Cash.L.refute _ _ q566) q514 rfl
   have q570 := fun (q513 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 25000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q483 _ _ _
     (RankCircuits.Cash.L.refute _ _ q568) (RankCircuits.Cash.L.refute _ _ q568) q513 rfl
   have q572 := fun (q512 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q432 50000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q486 _ _ _
     (RankCircuits.Cash.L.refute _ _ q570) (RankCircuits.Cash.L.refute _ _ q570) q512 rfl
   have q574 := fun (q511 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q506) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q489 _ _ _ (RankCircuits.Cash.L.refute _ _ q572) (RankCircuits.Cash.L.refute _ _ q572) q511 rfl
   have q575 := RankCircuits.Cash.L.negD _ _ _ q507 (RankCircuits.Cash.L.refute _ _ q574)
   have q577 := fun (q505 : q491 ≤ 0) => have q510 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q509 q505 :); have q576 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q510) q575 :);
     (RankCircuits.Cash.L.botD _ q576 :)
   have q578 := fun (q495 : RankCircuits.Cash.L.D q497 6) => have q504 := (fun (q499 : 0 < q492) => have q501 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q500 q499 :);
     have q502 := (@RankCircuits.Cash.L.packD ℝ _ q497 RankCircuits.Cash.Proof.Kind.gt q501 :); (RankCircuits.Cash.L.botD _ (RankCircuits.Cash.L.intersect _ 1 _ q502 q495) :) :); (Or.elim (And.left (And.right q498)) q504 q577 :)
   have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q496) (@Eq.refl Bool true)
   have q580 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q492 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q497 q497 (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q492) q579
   have q581 := @Eq.trans ℝ (1 / q491) (1 * q492) q497 (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 q491) q580
   have q582 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q496 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q583 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q491) q497 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q496) q581 q582
   have q584 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q583 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q585 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q584 (@I_reserve p (r f))
   have q586 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q496 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q587 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q306) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q496) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q306) q497 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q307 q586 q35
   have q588 := RankCircuits.Cash.L.negD _ _ 5 q587 (RankCircuits.Cash.L.packD _ _ q585)
   have q589 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Real.log q4)
   have q590 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q589
   have q591 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q306 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q592 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q306) q497 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q306) RankCircuits.Cash.Proof.z q497 q591 (@RankCircuits.Cash.Proof.azl ℝ q8 q497)
   let q593 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
   have q594 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q593 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q595 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q491⁻¹) 1 RankCircuits.Cash.Proof.eps)
   have q596 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q594 (@RankCircuits.Cash.Proof.azr ℝ q8 q595)
   let q597 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q593
   have q598 := @RankCircuits.Cash.L.topD ℝ q8 (RankCircuits.Cash.Proof.node q595 q597)
   have q600 := fun (q431 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q306) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q494 q590 q592 q596 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q578) q431 q588 q598
     (@Eq.refl Bool true)
   have q601 := RankCircuits.Cash.L.negD _ _ _ q307 (RankCircuits.Cash.L.refute _ _ q600)
   have q604 := fun (q430 : q4 ≤ 0) => have q602 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q310 q430 :); have q603 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q602) q601 :);
     (RankCircuits.Cash.L.botD _ q603 :)
   have q605 := fun (q424 : RankCircuits.Cash.L.D q298 6) => have q429 := (fun (q426 : 0 < q270) => have q427 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q301 q426 :);
     have q428 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q427) q424 :); (RankCircuits.Cash.L.botD _ q428 :) :); (Or.elim (And.left (And.right q425)) q429 q604 :)
   have q608 := RankCircuits.Cash.Proof.preL q404 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q407)
   have q609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q608 rfl
   have q610 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q404) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q406) q609
   have q611 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 q404 q405) q610
   have q612 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 2) q611 q418
   have q613 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q264 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q614 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q613
   have q615 := @RankCircuits.Cash.Proof.ajs ℝ q8 q409 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q264)
   have q616 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q612 q614 q615
   have q617 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q616 (And.right (@C_rule p (r f)))
   have q618 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q264 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q619 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q408 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q620 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q618 q619 q35
   have q621 := RankCircuits.Cash.L.negD _ _ 5 q620 (RankCircuits.Cash.L.packD _ _ q617)
   have q622 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q408 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q623 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q613 q622 q35
   have q624 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q264) q409 q265 RankCircuits.Cash.Proof.z q409 q618 (@RankCircuits.Cash.Proof.azl ℝ q8 q409)
   have q625 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q283 (@RankCircuits.Cash.Proof.azl ℝ q8 q411)
   have q626 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q410 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q385 q626 q35
   let q628 := RankCircuits.Cash.Proof.node q267 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q410)
   have q629 := RankCircuits.Cash.L.negD _ _ _ q627 (@RankCircuits.Cash.L.topD ℝ q8 q628)
   have q637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q410) rfl
   have q638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) q147 rfl
   have q639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q413) (@Eq.refl Bool true)
   let q640 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q413
   have q641 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q640
   have q642 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q638 q639 q641
   let q643 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q410
   have q644 := @RankCircuits.Cash.Proof.aj ℝ q8 q643 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q640)
   have q645 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q637 q642 q644
   let q646 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨24020248738570842879, 0, 199999999⟩ RankCircuits.Cash.Proof.eps) q399
   have q647 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 346538932641, 1⟩) (⟨1, 0, 7⟩)
     (⟨0, 1386155730563, 7⟩) rfl
   let q648 := RankCircuits.Cash.Proof.node q396 q640
   have q649 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q396 q640) (@RankCircuits.Cash.Proof.aj ℝ q8 q648 q397)
   let q650 := RankCircuits.Cash.Proof.node q648 q397
   have q651 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1386155730563, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q650
   have q652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q647 q649 q651
   let q653 := RankCircuits.Cash.Proof.node q646 q643
   have q654 := @RankCircuits.Cash.Proof.aj ℝ q8 q653 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1386155730563, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q650)
   have q655 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q646 q643) q652 q654
   have q657 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl
   let q658 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)
   have q659 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q658
   let q660 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)
   have q661 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q660
   have q662 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q53
   have q663 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q662 rfl
   let q664 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q658) 1 RankCircuits.Cash.Proof.eps
   have q665 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q664 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q666 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q664 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q667 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q660) 1 RankCircuits.Cash.Proof.eps
   let q668 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q667
   have q669 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q666 (@RankCircuits.Cash.Proof.azl ℝ q8 q668)
   have q670 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q659 q661 q663 q665 q669
   have q671 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q667 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q672 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q666 q671 q35
   have q673 := RankCircuits.Cash.L.negD _ _ 4 q672 (RankCircuits.Cash.L.packD _ _ q670)
   have q674 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q664) (@Eq.refl Bool true)
   have q675 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q667) rfl
   let q676 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q664
   let q677 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q667
   have q678 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q674 q675 (@RankCircuits.Cash.Proof.aj ℝ q8 q676 q677)
   have q679 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q657 q678 q673
   have q680 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node q676 q677) RankCircuits.Cash.Proof.Kind.eq q679
   have q681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q664) rfl
   have q682 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q667) rfl
   let q683 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q667
   have q684 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q664) q683
   have q685 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q681 q682 q684
   let q688 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)
   let q689 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q688) 1 RankCircuits.Cash.Proof.eps
   let q690 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q169
   let q691 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q676 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q689)) q690
   have q692 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q688
   have q693 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q53
   have q694 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q693 rfl
   let q695 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q689
   have q696 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q689 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q697 := @RankCircuits.Cash.Proof.left1 ℝ _ q676 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q689) q695 RankCircuits.Cash.Proof.z q676 q696 (@RankCircuits.Cash.Proof.azr ℝ q8 q676)
   have q698 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q697 q170 (@RankCircuits.Cash.Proof.azr ℝ q8 q676)
   have q699 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q692 q85 q659 q694 (@RankCircuits.Cash.Proof.aj ℝ q8 q695 q175) q698
   have q702 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q53
   have q703 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q702 rfl
   let q705 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)
   have q706 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q53
   have q707 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q706 rfl
   have q709 := fun (q704 : RankCircuits.Cash.L.D q705 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q707 _ _ _ (RankCircuits.Cash.L.refute _ _ q185) (RankCircuits.Cash.L.refute _ _ q179) q704 rfl
   have q711 := fun (q701 : RankCircuits.Cash.L.D q688 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q703 _ _ _ (RankCircuits.Cash.L.refute _ _ q709) (RankCircuits.Cash.L.refute _ _ q709) q701 rfl
   have q713 := fun (q700 : RankCircuits.Cash.L.D q658 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q694 _ _ _ (RankCircuits.Cash.L.refute _ _ q711) (RankCircuits.Cash.L.refute _ _ q179) q700 rfl
   have q714 := @RankCircuits.Cash.L.weaken ℝ _ q658 1 3 rfl (RankCircuits.Cash.L.refute _ _ q713)
   have q716 := fun (q687 : RankCircuits.Cash.L.D q691 3) => RankCircuits.Cash.L.orClash _ _ _ _ q699 q714 q687
   have q717 := @RankCircuits.Cash.L.unpackD ℝ q8 q691 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q716)
   have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q169) rfl
   have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q664) rfl
   have q720 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q689) (@Eq.refl Bool true)
   let q721 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q664
   let q722 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q689
   have q723 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q719 q720 (@RankCircuits.Cash.Proof.aj ℝ q8 q721 q722)
   let q724 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q169
   have q725 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q721 q722) q724
   have q726 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q723 q718 q725
   let q727 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)
   have q728 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q727
   let q729 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)
   have q730 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q729
   have q731 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q53
   have q732 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q731 rfl
   let q733 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q727) 1 RankCircuits.Cash.Proof.eps
   have q734 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q733 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q735 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q733 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q736 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q729) 1 RankCircuits.Cash.Proof.eps
   let q737 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q736
   have q738 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q735 (@RankCircuits.Cash.Proof.azl ℝ q8 q737)
   have q739 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q728 q730 q732 q734 q738
   have q740 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q736 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q741 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q735 q740 q35
   have q742 := RankCircuits.Cash.L.negD _ _ 4 q741 (RankCircuits.Cash.L.packD _ _ q739)
   have q743 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q733) (@Eq.refl Bool true)
   have q744 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q736) rfl
   let q745 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q733
   let q746 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q736
   have q747 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q743 q744 (@RankCircuits.Cash.Proof.aj ℝ q8 q745 q746)
   have q748 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q657 q747 q742
   have q749 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node q745 q746) RankCircuits.Cash.Proof.Kind.eq q748
   have q750 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q733) rfl
   have q751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q736) rfl
   let q752 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q733
   let q753 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q736
   have q754 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q750 q751 (@RankCircuits.Cash.Proof.aj ℝ q8 q752 q753)
   let q755 := RankCircuits.Cash.Proof.node q722 q752
   have q756 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q722 q752) (@RankCircuits.Cash.Proof.aj ℝ q8 q721 q755)
   let q757 := RankCircuits.Cash.Proof.node q721 q755
   have q758 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q756 (@RankCircuits.Cash.Proof.aj ℝ q8 q757 q724)
   have q759 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q757 q724) q753
   have q760 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q758 q759
   have q761 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q717 q726) (RankCircuits.Cash.Proof.heqMul _ _ _ q749 q754) q760
   have q762 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q705
   let q763 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q705) 1 RankCircuits.Cash.Proof.eps
   have q764 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q763 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q765 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q763 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q766 := @RankCircuits.Cash.Proof.left1 ℝ _ q695 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q763) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q763) RankCircuits.Cash.Proof.z q695 q765 (@RankCircuits.Cash.Proof.azr ℝ q8 q695)
   have q767 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q762 q692 q703 q764 q766
   have q768 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q767)
   have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q689) rfl
   have q770 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q763) (@Eq.refl Bool true)
   let q771 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q763
   have q772 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q689) q771
   have q773 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q769 q770 q772
   have q774 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   let q775 := RankCircuits.Cash.Proof.pre q9 2 RankCircuits.Cash.Proof.eps
   have q776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q775) rfl
   have q777 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q774 q776 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q775) rfl
   have q779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 2 q53) rfl
   have q780 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q778 q779 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q781 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q775 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q782 := RankCircuits.Cash.Proof.pre q9 4 RankCircuits.Cash.Proof.eps
   have q783 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q782)
   let q784 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q782)
   have q785 := @RankCircuits.Cash.Proof.aj ℝ q8 q784 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q775)
   have q786 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q783 q781 q785
   have q787 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q777 q780 q786
   have q788 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q10) rfl
   have q789 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 1 q53) rfl
   have q790 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q788 q789 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q791 := RankCircuits.Cash.Proof.pre q9 3 RankCircuits.Cash.Proof.eps
   let q792 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q10
   let q793 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q791) q792
   have q794 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q784 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q775)) q793
   have q795 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q787 q790 q794
   have q796 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q53) rfl
   have q797 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q10) rfl
   have q798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 2 q53) rfl
   have q799 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q797 q798 (@RankCircuits.Cash.Proof.ajs ℝ _ q792 _)
   have q800 := @RankCircuits.Cash.Proof.ajs ℝ q8 q793 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q775)
   have q801 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q799 q796 q800
   have q802 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q775 (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   let q803 := RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q775
   have q804 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q802 (@RankCircuits.Cash.Proof.aj ℝ q8 q784 q803)
   have q805 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q791 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   have q806 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q10 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   have q807 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q805 q806 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q808 := RankCircuits.Cash.Proof.node q784 q803
   let q809 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q10
   let q810 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q791) q809
   have q811 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q804 q807 (@RankCircuits.Cash.Proof.aj ℝ q8 q808 q810)
   have q812 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q795 q801 q811
   let q813 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q775)
   let q814 := RankCircuits.Cash.Proof.node q813 q792
   have q815 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q814
   let q816 := RankCircuits.Cash.Proof.node q808 q810
   have q817 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q816
   let q818 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q814) 1 RankCircuits.Cash.Proof.eps
   have q819 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q818 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q820 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q818 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q821 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q816) 1 RankCircuits.Cash.Proof.eps
   have q822 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q821)
   have q823 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q820 q822
   have q824 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q815 q817 q812 q819 q823
   have q825 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q821 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q826 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q818) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q821) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q818) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q821) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q820 q825 q35
   have q827 := RankCircuits.Cash.L.negD _ _ 4 q826 (RankCircuits.Cash.L.packD _ _ q824)
   have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q818) (@Eq.refl Bool true)
   have q829 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q821) (@Eq.refl Bool true)
   let q830 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q818
   let q831 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q821
   have q832 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q828 q829 (@RankCircuits.Cash.Proof.aj ℝ q8 q830 q831)
   have q833 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q657 q832 q827
   have q834 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node q830 q831) RankCircuits.Cash.Proof.Kind.eq q833
   have q835 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q818) rfl
   have q836 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q821) rfl
   let q837 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q818
   let q838 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q821
   have q839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q835 q836 (@RankCircuits.Cash.Proof.aj ℝ q8 q837 q838)
   have q840 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q768 q773) (RankCircuits.Cash.Proof.heqMul _ _ _ q834 q839) (@RankCircuits.Cash.Proof.right0 ℝ _ q837 q838 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q771 q837 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q771 q837) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q838))
   have q841 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q689 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q842 := @RankCircuits.Cash.Proof.left0 ℝ _ q722 q752 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q689) RankCircuits.Cash.Proof.z q752 q841 (@RankCircuits.Cash.Proof.azl ℝ q8 q752)
   let q843 := RankCircuits.Cash.Proof.node q771 q837
   have q844 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q842 (@RankCircuits.Cash.Proof.aj ℝ q8 q752 q843)
   let q845 := RankCircuits.Cash.Proof.node q752 q843
   have q846 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q844 (@RankCircuits.Cash.Proof.aj ℝ q8 q721 q845)
   let q847 := RankCircuits.Cash.Proof.node q721 q845
   have q848 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q846 (@RankCircuits.Cash.Proof.aj ℝ q8 q847 q724)
   let q849 := RankCircuits.Cash.Proof.node q838 q753
   have q850 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q847 q724) q849
   have q851 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q848 (@RankCircuits.Cash.Proof.ajs ℝ q8 q753 q838) q850
   have q852 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q761 q840 q851
   let q856 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   let q857 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q856
   let q858 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
   have q859 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q858
   have q860 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q857
   have q862 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q53
   have q863 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q862 rfl
   let q865 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)
   have q866 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q53
   have q867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q866 rfl
   let q869 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)
   have q870 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q53
   have q871 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q870 rfl
   have q874 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q53
   have q875 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q874 rfl
   let q877 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)
   have q878 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q53
   have q879 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q878 rfl
   have q882 := fun (q880 : RankCircuits.Cash.L.D q660 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q663 _ _ _ (RankCircuits.Cash.L.refute _ _ q713) (RankCircuits.Cash.L.refute _ _ q713) q880 rfl
   have q884 := fun (q876 : RankCircuits.Cash.L.D q877 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q879 _ _ _ (RankCircuits.Cash.L.refute _ _ q882) (RankCircuits.Cash.L.refute _ _ q179) q876 rfl
   have q886 := fun (q873 : RankCircuits.Cash.L.D q727 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q875 _ _ _ (RankCircuits.Cash.L.refute _ _ q884) (RankCircuits.Cash.L.refute _ _ q884) q873 rfl
   have q888 := fun (q872 : RankCircuits.Cash.L.D q729 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q732 _ _ _ (RankCircuits.Cash.L.refute _ _ q886) (RankCircuits.Cash.L.refute _ _ q886) q872 rfl
   have q890 := fun (q868 : RankCircuits.Cash.L.D q869 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q871 _ _ _ (RankCircuits.Cash.L.refute _ _ q888) (RankCircuits.Cash.L.refute _ _ q179) q868 rfl
   have q892 := fun (q864 : RankCircuits.Cash.L.D q865 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q867 _ _ _ (RankCircuits.Cash.L.refute _ _ q890) (RankCircuits.Cash.L.refute _ _ q890) q864 rfl
   have q894 := fun (q861 : RankCircuits.Cash.L.D q858 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q863 _ _ _ (RankCircuits.Cash.L.refute _ _ q892) (RankCircuits.Cash.L.refute _ _ q892) q861 rfl
   have q895 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q200 q162 q707
   have q896 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q895 q703
   have q897 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q896 q162 q694
   have q898 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q897 q663
   have q899 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q898 q162 q879
   have q900 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q899 q875
   have q901 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q900 q732
   have q902 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q901 q162 q871
   have q903 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q902 q867
   have q904 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q903 q863
   have q905 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q856 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q906 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q905
   have q907 := @RankCircuits.Cash.Proof.aj ℝ q8 q858 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q856)
   have q908 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q904 q906 q907
   have q909 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q908 (Stage.cast_A p)
   have q910 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q856 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q911 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q910 (@RankCircuits.Cash.Proof.azr ℝ q8 q858)
   let q912 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q857) 1 RankCircuits.Cash.Proof.eps
   have q913 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q912 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q914 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q858) 1 RankCircuits.Cash.Proof.eps
   let q915 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q914
   have q916 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q913 (@RankCircuits.Cash.Proof.azr ℝ q8 q915)
   let q917 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q912
   let q918 := RankCircuits.Cash.Proof.node q915 q917
   have q920 := fun (q855 : RankCircuits.Cash.L.D q857 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q859 q860 q911 q916 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q894) q855 (RankCircuits.Cash.L.packD _ _ q909)
     (@RankCircuits.Cash.L.topD ℝ q8 q918) (@Eq.refl Bool true)
   have q922 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q8 q6)
   let q930 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 64 RankCircuits.Cash.Proof.eps)
   have q931 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 32 32 q53) rfl
   have q933 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 16 16 q53) rfl
   have q935 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 8 q53) rfl
   have q937 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q53) rfl
   have q939 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q53) rfl
   have q941 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q53) rfl
   have q943 := fun (q940 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q941 _ _ _
     (RankCircuits.Cash.L.refute _ _ q920) (RankCircuits.Cash.L.refute _ _ q920) q940 rfl
   have q945 := fun (q938 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q939 _ _ _
     (RankCircuits.Cash.L.refute _ _ q943) (RankCircuits.Cash.L.refute _ _ q943) q938 rfl
   have q947 := fun (q936 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q937 _ _ _
     (RankCircuits.Cash.L.refute _ _ q945) (RankCircuits.Cash.L.refute _ _ q945) q936 rfl
   have q949 := fun (q934 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 16 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q935 _ _ _
     (RankCircuits.Cash.L.refute _ _ q947) (RankCircuits.Cash.L.refute _ _ q947) q934 rfl
   have q951 := fun (q932 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 32 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q933 _ _ _
     (RankCircuits.Cash.L.refute _ _ q949) (RankCircuits.Cash.L.refute _ _ q949) q932 rfl
   have q953 := fun (q929 : RankCircuits.Cash.L.D q930 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q931 _ _ _ (RankCircuits.Cash.L.refute _ _ q951) (RankCircuits.Cash.L.refute _ _ q951) q929 rfl
   have q954 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 2 _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 q857 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 q857
     (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5)) q941) q939) q937
   have q955 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q954 q935
   have q956 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q955 q933
   have q957 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q956 q931
   have q958 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q957 q343 (@RankCircuits.Cash.Proof.aj ℝ _ q930 _)
   have q959 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q958 (Stage.cast_rows p)
   have q960 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q930
   have q961 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Real.log q6)
   have q962 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q961
   have q963 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q341 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q964 := @RankCircuits.Cash.Proof.left1 ℝ _ q930 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q341) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q341) RankCircuits.Cash.Proof.z q930 q963 (@RankCircuits.Cash.Proof.azr ℝ q8 q930)
   have q965 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (Real.log q6) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q966 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q930) 1 RankCircuits.Cash.Proof.eps)
   have q967 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q965 (@RankCircuits.Cash.Proof.azr ℝ q8 q966)
   have q968 := @RankCircuits.Cash.L.topD ℝ q8 (RankCircuits.Cash.Proof.node q966 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q6) 1 RankCircuits.Cash.Proof.eps)))
   have q970 := fun (q928 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q341) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q960 q962 q964 q967 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q953) q928
     (RankCircuits.Cash.L.packD _ _ q959) q968 (@Eq.refl Bool true)
   have q971 := RankCircuits.Cash.L.negD _ _ _ q342 (RankCircuits.Cash.L.refute _ _ q970)
   have q974 := fun (q927 : q6 ≤ 0) => have q972 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q345 q927 :); have q973 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q972) q971 :);
     (RankCircuits.Cash.L.botD _ q973 :)
   have q975 := fun (q921 : RankCircuits.Cash.L.D q333 6) => have q926 := (fun (q923 : 0 < q324) => have q924 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q336 q923 :);
     have q925 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q924) q921 :); (RankCircuits.Cash.L.botD _ q925 :) :); (Or.elim (And.left (And.right q922)) q926 q974 :)
   have q977 := fun (q854 : RankCircuits.Cash.L.D q327 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q329 _ _ _ (RankCircuits.Cash.L.refute _ _ q920) (RankCircuits.Cash.L.refute _ _ q975) q854 rfl
   have q982 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 7⟩) rfl
   have q983 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q367) rfl
   have q984 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q369) rfl
   have q985 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q983 q984 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q987 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q877
   let q988 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q877) 1 RankCircuits.Cash.Proof.eps
   have q989 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q988 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q990 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q988 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q991 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q988
   let q992 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q988
   have q993 := @RankCircuits.Cash.Proof.left1 ℝ _ q745 q991 q992 RankCircuits.Cash.Proof.z q745 q990 (@RankCircuits.Cash.Proof.azr ℝ q8 q745)
   have q994 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q987 q728 q875 q989 q993
   have q995 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q994)
   let q997 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q292) 1 RankCircuits.Cash.Proof.eps
   let q998 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q997
   let q999 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q370 q998) q275
   have q1000 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q292
   have q1001 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1000 q278 q322 q358 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.both ℝ _ _ q275 _ _ q370 _ q370 (@RankCircuits.Cash.Proof.left1 ℝ _ q370 q998 _ _ q370
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q997 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q370)) q387 (@RankCircuits.Cash.Proof.azr ℝ _ q370))
   have q1006 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q274) rfl
   have q1007 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q369) rfl
   have q1008 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q997) rfl
   have q1009 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1007 q1008 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1010 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q369
   let q1011 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q997
   let q1012 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q274
   have q1013 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1010 q1011) q1012
   have q1014 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1009 q1006 q1013
   let q1015 := RankCircuits.Cash.Proof.node q991 q1010
   have q1016 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q991 q1010) (@RankCircuits.Cash.Proof.aj ℝ q8 q745 q1015)
   let q1017 := RankCircuits.Cash.Proof.node q745 q1015
   have q1018 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1016 (@RankCircuits.Cash.Proof.aj ℝ q8 q1017 q1011)
   have q1019 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1017 q1011) q1012
   have q1020 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1018 q1019
   have q1022 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q369 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1023 := @RankCircuits.Cash.Proof.right1 ℝ _ q991 q1010 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q369) RankCircuits.Cash.Proof.z q991 q1022 (@RankCircuits.Cash.Proof.azr ℝ q8 q991)
   let q1024 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q367
   have q1025 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1023 (@RankCircuits.Cash.Proof.aj ℝ q8 q1024 q991)
   let q1026 := RankCircuits.Cash.Proof.node q1024 q991
   have q1027 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1025 (@RankCircuits.Cash.Proof.aj ℝ q8 q745 q1026)
   let q1028 := RankCircuits.Cash.Proof.node q745 q1026
   have q1029 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1027 (@RankCircuits.Cash.Proof.aj ℝ q8 q1028 q1011)
   have q1030 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1028 q1011) q1012
   have q1031 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1029 q1030
   have q1033 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q733 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1034 := @RankCircuits.Cash.Proof.left0 ℝ _ q752 q843 q745 RankCircuits.Cash.Proof.z q843 q1033 (@RankCircuits.Cash.Proof.azl ℝ q8 q843)
   let q1035 := RankCircuits.Cash.Proof.node q843 q1026
   have q1036 := @RankCircuits.Cash.Proof.right0 ℝ _ q745 q1026 q845 q843 q1035 q1034 (@RankCircuits.Cash.Proof.aj ℝ q8 q843 q1026)
   have q1037 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1036 (@RankCircuits.Cash.Proof.aj ℝ q8 q721 q1035)
   let q1038 := RankCircuits.Cash.Proof.node q721 q1035
   let q1039 := RankCircuits.Cash.Proof.node q1011 q724
   have q1040 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1037 (@RankCircuits.Cash.Proof.ajs ℝ q8 q724 q1011) (@RankCircuits.Cash.Proof.aj ℝ q8 q1038 q1039)
   have q1041 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1038 q1039) (RankCircuits.Cash.Proof.node q849 q1012)
   have q1042 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1040 (@RankCircuits.Cash.Proof.aj ℝ q8 q849 q1012) q1041
   have q1044 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q664 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q1045 := @RankCircuits.Cash.Proof.left1 ℝ _ q653 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q664) q721 RankCircuits.Cash.Proof.z q653 q1044 (@RankCircuits.Cash.Proof.azr ℝ q8 q653)
   have q1046 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1045 (@RankCircuits.Cash.Proof.aj ℝ q8 q653 q1035)
   let q1047 := RankCircuits.Cash.Proof.node q653 q1035
   have q1048 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1046 (@RankCircuits.Cash.Proof.aj ℝ q8 q1047 q1039)
   have q1049 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q274 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1050 := @RankCircuits.Cash.Proof.left1 ℝ _ q648 q397 q1012 RankCircuits.Cash.Proof.z q648 q1049 (@RankCircuits.Cash.Proof.azr ℝ q8 q648)
   let q1051 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1386155730563, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q683
   let q1052 := RankCircuits.Cash.Proof.node q849 q1051
   have q1053 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q1051 q849) q1050 (@RankCircuits.Cash.Proof.aj ℝ q8 q1052 q648)
   have q1054 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1047 q1039) (RankCircuits.Cash.Proof.node q1052 q648)
   have q1055 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1048 q1053 q1054
   have q1057 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q76
   have q1058 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q72
   let q1059 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
   have q1060 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1059 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1061 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1059 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1062 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q72) 1 RankCircuits.Cash.Proof.eps
   let q1063 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1062
   have q1064 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1061 (@RankCircuits.Cash.Proof.azl ℝ q8 q1063)
   have q1065 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1057 q1058 q74 q1060 q1064
   have q1066 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1062 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1067 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1061 q1066 q35
   have q1068 := RankCircuits.Cash.L.negD _ _ 4 q1067 (RankCircuits.Cash.L.packD _ _ q1065)
   have q1069 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1059) (@Eq.refl Bool true)
   have q1070 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1062) rfl
   let q1071 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1059
   let q1072 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1062
   have q1073 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1069 q1070 (@RankCircuits.Cash.Proof.aj ℝ q8 q1071 q1072)
   have q1074 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q657 q1073 q1068
   have q1075 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node q1071 q1072) RankCircuits.Cash.Proof.Kind.eq q1074
   have q1076 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1059) rfl
   have q1077 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1062) rfl
   let q1078 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q1059
   let q1079 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1062
   have q1080 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1076 q1077 (@RankCircuits.Cash.Proof.aj ℝ q8 q1078 q1079)
   have q1081 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q405))
   let q1082 := Real.log q405
   let q1083 := RankCircuits.Cash.Proof.pre q1082 1 RankCircuits.Cash.Proof.eps
   have q1084 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1083 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1085 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q1082) q1084
   let q1086 := Real.log q405⁻¹
   let q1087 := RankCircuits.Cash.Proof.pre q1086 1 RankCircuits.Cash.Proof.eps
   have q1088 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1087 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1089 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q1086) q1088
   have q1090 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1083) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1087)
   have q1091 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1085 q1089 q1090
   have q1092 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1091 q1081
   have q1093 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1083 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1094 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1087 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1095 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1083
   let q1096 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1087
   have q1097 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1083) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1087) q1095 q1096 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1093 q1094 q35
   have q1098 := RankCircuits.Cash.L.negD _ _ 4 q1097 (RankCircuits.Cash.L.packD _ _ q1092)
   have q1099 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node q1095 q1096) RankCircuits.Cash.Proof.Kind.eq q1098
   have q1100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1083) (@Eq.refl Bool true)
   have q1101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1087) (@Eq.refl Bool true)
   let q1102 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q1083
   let q1103 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q1087
   have q1104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1100 q1101 (@RankCircuits.Cash.Proof.aj ℝ q8 q1102 q1103)
   have q1105 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1075 q1080) (RankCircuits.Cash.Proof.heqMul _ _ _ q1099 q1104) (@RankCircuits.Cash.Proof.right0 ℝ _ q1102 q1103 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q1078 q1079 q1102 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1078 q1102) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1079)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1103))
   have q1107 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q1108 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1107 (@RankCircuits.Cash.Proof.azl ℝ q8 q292)
   have q1109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q53 rfl
   have q1110 := @RankCircuits.Cash.L.topD ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q1111 := RankCircuits.Cash.L.posScaleD _ _ _ _ q657 q1109 q1110
   have q1112 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q1113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q53 rfl
   have q1114 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 2) q1113
   have q1115 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) q1114 q1109
   have q1116 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 2) q1115
   have q1117 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q291 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1118 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q1117
   have q1119 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q291)
   have q1120 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1116 q1118 q1119
   have q1121 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1120 (And.right (@Stage.stake_rule p (scene f.s)))
   have q1122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   have q1123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q291) rfl
   have q1124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1122 q1123 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1125 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q92 q1124 (RankCircuits.Cash.L.packD _ _ q1121)
   have q1126 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q291 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1127 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q138 q1126 q35
   have q1128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q53 rfl
   have q1129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q291) rfl
   have q1130 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q292
   have q1131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1128 q1129 q1130
   have q1132 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q657 q1131 (RankCircuits.Cash.L.negD _ _ _ q1127 q1125)
   have q1135 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q997 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1135 q154 q35
   have q1139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q997) rfl
   have q1140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) q147 rfl
   have q1141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1139 q1140 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1145 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q306
   let q1146 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1145) 1 RankCircuits.Cash.Proof.eps
   let q1147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1146
   let q1148 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1147 q597) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1149 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q1145
   have q1150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q306) rfl
   have q1151 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q90 q590 q1149 q1150 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q1147 _ q1147
     (@RankCircuits.Cash.Proof.left1 ℝ _ q1147 q597 _ _ q1147 q594 (@RankCircuits.Cash.Proof.azr ℝ _ q1147)) q249 (@RankCircuits.Cash.Proof.azr ℝ _ q1147))
   have q1152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q306) rfl
   have q1153 := RankCircuits.Cash.L.posScaleD _ _ _ _ q92 q1152 (@RankCircuits.Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (RankCircuits.Cash.L.refute _ _ q600))
   have q1155 := fun (q1144 : RankCircuits.Cash.L.D q1148 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1151 q1153 q1144
   have q1156 := @RankCircuits.Cash.L.unpackD ℝ q8 q1148 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1155)
   have q1157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1146) (@Eq.refl Bool true)
   have q1158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q593) rfl
   let q1159 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q1146
   let q1160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q593
   have q1161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1157 q1158 (@RankCircuits.Cash.Proof.aj ℝ q8 q1159 q1160)
   have q1162 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1159 q1160) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1161 q638 q1162
   have q1164 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q80
   have q1165 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q169 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1166 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q169 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1167 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q80) 1 RankCircuits.Cash.Proof.eps
   let q1168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1167
   have q1169 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1166 (@RankCircuits.Cash.Proof.azl ℝ q8 q1168)
   have q1170 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q85 q1164 q82 q1165 q1169
   have q1171 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1166 q1171 q35
   have q1173 := RankCircuits.Cash.L.negD _ _ 4 q1172 (RankCircuits.Cash.L.packD _ _ q1170)
   have q1174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q169) rfl
   have q1175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1167) rfl
   have q1176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1174 q1175 (@RankCircuits.Cash.Proof.aj ℝ _ q175 _)
   have q1177 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q657 q1176 q1173
   have q1178 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1167)) RankCircuits.Cash.Proof.Kind.eq q1177
   have q1179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q169) rfl
   have q1180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1167) rfl
   have q1181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1179 q1180 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1182 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1156 q1163) (RankCircuits.Cash.Proof.heqMul _ _ _ q1178 q1181) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q1159 q1160 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1159 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q1160 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1183 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q997
   let q1184 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1078 q1102) q1183
   let q1185 := RankCircuits.Cash.Proof.node q1159 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q169)
   let q1186 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1167
   let q1187 := RankCircuits.Cash.Proof.node q1079 q1160
   have q1188 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q1079 q1160) (@RankCircuits.Cash.Proof.aj ℝ q8 q1186 q1187)
   let q1189 := RankCircuits.Cash.Proof.node q1184 q1185
   let q1190 := RankCircuits.Cash.Proof.node q1186 q1187
   have q1191 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q1184 q1185) q1188 (@RankCircuits.Cash.Proof.aj ℝ q8 q1189 q1190)
   have q1192 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1193 := @RankCircuits.Cash.Proof.left1 ℝ _ q1103 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q1103 q1192 (@RankCircuits.Cash.Proof.azr ℝ q8 q1103)
   have q1194 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1189 q1190) q1103
   have q1195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1191 q1193 q1194
   have q1197 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q10) rfl
   have q1199 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q11
   have q1200 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q774 q1198 q1199
   have q1201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q10) rfl
   have q1202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q53) rfl
   have q1203 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1201 q1202 (@RankCircuits.Cash.Proof.ajs ℝ _ q11 _)
   have q1204 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1205 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q775)
   have q1206 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1205 q1204 (@RankCircuits.Cash.Proof.aj ℝ q8 q813 q792)
   have q1207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1200 q1203 q1206
   have q1208 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1209 := @RankCircuits.Cash.Proof.left1 ℝ _ q830 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q13) RankCircuits.Cash.Proof.z q830 q1208 (@RankCircuits.Cash.Proof.azr ℝ q8 q830)
   have q1210 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q15 q815 q1207 q1197 q1209
   have q1211 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1210)
   have q1212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q818) rfl
   have q1213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) (@Eq.refl Bool true)
   let q1214 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q818
   let q1215 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q1216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1212 q1213 (@RankCircuits.Cash.Proof.aj ℝ q8 q1214 q1215)
   let q1218 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1071 q690) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1167)
   have q1219 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q170 (@RankCircuits.Cash.Proof.azr ℝ q8 q1071)
   have q1220 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1219 q1220 (@RankCircuits.Cash.Proof.azr ℝ q8 q1071)
   have q1222 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1164 q85 q1057 q78 (@RankCircuits.Cash.Proof.ajs ℝ q8 q1168 q175) q1221
   have q1223 := @RankCircuits.Cash.L.weaken ℝ _ q76 1 3 rfl (RankCircuits.Cash.L.refute _ _ q183)
   have q1225 := fun (q1217 : RankCircuits.Cash.L.D q1218 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1222 q1223 q1217
   have q1226 := @RankCircuits.Cash.L.unpackD ℝ q8 q1218 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1225)
   have q1227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1167) rfl
   have q1228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1059) rfl
   have q1229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q169) rfl
   let q1230 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1059
   let q1231 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q169
   have q1232 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1228 q1229 (@RankCircuits.Cash.Proof.aj ℝ q8 q1230 q1231)
   let q1233 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q1167
   have q1234 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1230 q1231) q1233
   have q1235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1232 q1227 q1234
   have q1236 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1211 q1216) (RankCircuits.Cash.Proof.heqMul _ _ _ q1226 q1235) (@RankCircuits.Cash.Proof.left1 ℝ _ q1214 q1215 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1233 q1215 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1215 q1233) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1214 _))
   let q1238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q763
   let q1239 := RankCircuits.Cash.Proof.node q1238 (RankCircuits.Cash.Proof.node q690 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1062))
   have q1240 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1062 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1241 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q170 q1240 q35
   have q1242 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1241 (@RankCircuits.Cash.Proof.azr ℝ q8 q1238)
   have q1243 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1058 q85 q762 q707 (@RankCircuits.Cash.Proof.ajs ℝ q8 q1063 q175) q1242
   have q1244 := @RankCircuits.Cash.L.weaken ℝ _ q705 1 3 rfl (RankCircuits.Cash.L.refute _ _ q709)
   have q1246 := fun (q1237 : RankCircuits.Cash.L.D q1239 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1243 q1244 q1237
   have q1247 := @RankCircuits.Cash.L.unpackD ℝ q8 q1239 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1246)
   have q1248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q763) rfl
   have q1249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q169) rfl
   have q1250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1062) rfl
   have q1251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1249 q1250 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1252 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q763
   let q1253 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q169
   let q1254 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1062
   have q1255 := @RankCircuits.Cash.Proof.aj ℝ q8 q1252 (RankCircuits.Cash.Proof.node q1253 q1254)
   have q1256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1248 q1251 q1255
   let q1258 := RankCircuits.Cash.Proof.pre q324 1 q306
   let q1259 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1258
   let q1260 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1259) 1 RankCircuits.Cash.Proof.eps
   let q1261 := RankCircuits.Cash.Proof.pre (Real.log q6⁻¹) 1 RankCircuits.Cash.Proof.eps
   let q1262 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1261
   let q1263 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1147 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1260)) q1262
   have q1264 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Real.log q6⁻¹)
   have q1265 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q6 q6 _ q333 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6)
     (@RankCircuits.Cash.Proof.normAtom ℝ q8 q324)) q1264
   have q1266 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q1259
   have q1267 := RankCircuits.Cash.Proof.preR q324 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q306)
   have q1268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q1267 rfl
   have q1269 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1261 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1270 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1271 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1260
   have q1272 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1270 (@RankCircuits.Cash.Proof.azl ℝ q8 q1271)
   have q1273 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1272 q1269 (@RankCircuits.Cash.Proof.azr ℝ q8 q1271)
   have q1274 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1149 q1265 q1266 q1268 (@RankCircuits.Cash.Proof.aj ℝ q8 q1147 q1262) q1273
   have q1275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1258) rfl
   let q1277 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1258
   have q1278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1267 rfl
   have q1280 := fun (q1276 : RankCircuits.Cash.L.D q1277 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1278 _ _ _ (RankCircuits.Cash.L.refute _ _ q600) (RankCircuits.Cash.L.refute _ _ q975) q1276 rfl
   have q1281 := @RankCircuits.Cash.L.weaken ℝ _ q1277 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1280)
   have q1282 := RankCircuits.Cash.L.posScaleD _ _ _ _ q92 q1275 q1281
   have q1283 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1284 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1285 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1260 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1286 := @RankCircuits.Cash.Proof.both ℝ _ q1147 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1260) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1146) q1271 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1284 q1285 q35
   have q1287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1286 q1283 q35
   have q1289 := fun (q1257 : RankCircuits.Cash.L.D q1263 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1274 q1282 (RankCircuits.Cash.L.negD _ _ _ q1287 q1257)
   have q1290 := @RankCircuits.Cash.L.unpackD ℝ q8 q1263 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1289)
   have q1291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1261) (@Eq.refl Bool true)
   have q1292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1146) rfl
   have q1293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1260) rfl
   let q1294 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q1146
   let q1295 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q1260
   have q1296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1292 q1293 (@RankCircuits.Cash.Proof.aj ℝ q8 q1294 q1295)
   let q1297 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q1261
   have q1298 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1294 q1295) q1297
   have q1299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1296 q1291 q1298
   let q1300 := RankCircuits.Cash.Proof.node q1294 q1253
   let q1301 := RankCircuits.Cash.Proof.node q1254 q1295
   have q1302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q1253 q1294) (@RankCircuits.Cash.Proof.aj ℝ q8 q1254 q1295) (@RankCircuits.Cash.Proof.aj ℝ q8 q1300 q1301)
   let q1303 := RankCircuits.Cash.Proof.node q1300 q1301
   have q1304 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1302 (@RankCircuits.Cash.Proof.aj ℝ q8 q1252 q1303)
   have q1305 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1252 q1303) q1297
   have q1306 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1304 q1305
   have q1307 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1247 q1256) (RankCircuits.Cash.Proof.heqMul _ _ _ q1290 q1299) q1306
   have q1308 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q869
   have q1309 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q865
   let q1310 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q869) 1 RankCircuits.Cash.Proof.eps
   have q1311 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1310 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1312 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1310 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1313 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q865) 1 RankCircuits.Cash.Proof.eps
   have q1314 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1313)
   have q1315 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1312 q1314
   have q1316 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1308 q1309 q867 q1311 q1315
   have q1317 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1313 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1318 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1310) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1313) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1310) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1313) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1312 q1317 q35
   have q1319 := RankCircuits.Cash.L.negD _ _ 4 q1318 (RankCircuits.Cash.L.packD _ _ q1316)
   have q1320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1310) rfl
   have q1321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1313) (@Eq.refl Bool true)
   let q1322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1310
   let q1323 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1313
   have q1324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1320 q1321 (@RankCircuits.Cash.Proof.aj ℝ q8 q1322 q1323)
   have q1325 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q657 q1324 q1319
   have q1326 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node q1322 q1323) RankCircuits.Cash.Proof.Kind.eq q1325
   have q1327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1310) rfl
   have q1328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1313) rfl
   let q1329 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1310
   let q1330 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q1313
   have q1331 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1327 q1328 (@RankCircuits.Cash.Proof.aj ℝ q8 q1329 q1330)
   let q1332 := RankCircuits.Cash.Proof.node q1301 q1329
   have q1333 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q1301 q1329) (@RankCircuits.Cash.Proof.aj ℝ q8 q1300 q1332)
   let q1334 := RankCircuits.Cash.Proof.node q1300 q1332
   have q1335 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1333 (@RankCircuits.Cash.Proof.aj ℝ q8 q1252 q1334)
   let q1336 := RankCircuits.Cash.Proof.node q1297 q1330
   have q1337 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1252 q1334) q1336
   have q1338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1335 (@RankCircuits.Cash.Proof.aj ℝ q8 q1297 q1330) q1337
   have q1339 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1307 (RankCircuits.Cash.Proof.heqMul _ _ _ q1326 q1331) q1338
   have q1340 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q169 (⟨0, 16, 0⟩) (⟨0, 8, 0⟩) (⟨0, 24, 0⟩) rfl
   let q1341 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q169
   have q1342 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1340 (@RankCircuits.Cash.Proof.aj ℝ q8 q1294 q1341)
   let q1343 := RankCircuits.Cash.Proof.node q1294 q1341
   have q1344 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1342 (@RankCircuits.Cash.Proof.aj ℝ q8 q1230 q1343)
   let q1345 := RankCircuits.Cash.Proof.node q1215 q1233
   let q1346 := RankCircuits.Cash.Proof.node q1230 q1343
   let q1347 := RankCircuits.Cash.Proof.node q1345 q1332
   have q1348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1344 (@RankCircuits.Cash.Proof.aj ℝ q8 q1345 q1332) (@RankCircuits.Cash.Proof.aj ℝ q8 q1346 q1347)
   let q1349 := RankCircuits.Cash.Proof.node q1252 q1214
   let q1350 := RankCircuits.Cash.Proof.node q1346 q1347
   have q1351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q1214 q1252) q1348 (@RankCircuits.Cash.Proof.aj ℝ q8 q1349 q1350)
   have q1352 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1349 q1350) q1336
   have q1353 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1351 q1352
   have q1354 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1236 q1339 q1353
   have q1355 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1059 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q1356 := @RankCircuits.Cash.Proof.left0 ℝ _ q1078 q1102 q1230 RankCircuits.Cash.Proof.z q1102 q1355 (@RankCircuits.Cash.Proof.azl ℝ q8 q1102)
   let q1357 := RankCircuits.Cash.Proof.node q1102 q1183
   have q1358 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q1078 q1102) q1183 q1230 q1102 q1357 q1356 (@RankCircuits.Cash.Proof.aj ℝ q8 q1102 q1183)
   have q1359 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1146 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1360 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q169 (⟨0, 32, 0⟩) (⟨0, 24, 0⟩) (⟨0, 56, 0⟩) rfl
   let q1361 := RankCircuits.Cash.Proof.leaf ⟨0, 56, 0⟩ q169
   have q1362 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1359 q1360 (@RankCircuits.Cash.Proof.azl ℝ q8 q1361)
   have q1363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1358 q1362 (@RankCircuits.Cash.Proof.aj ℝ q8 q1357 q1361)
   have q1364 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1167 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q1365 := @RankCircuits.Cash.Proof.right1 ℝ _ q1215 q1233 q1186 RankCircuits.Cash.Proof.z q1215 q1364 (@RankCircuits.Cash.Proof.azr ℝ q8 q1215)
   have q1366 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1062 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q1367 := @RankCircuits.Cash.Proof.left0 ℝ _ q1079 q1160 q1254 RankCircuits.Cash.Proof.z q1160 q1366 (@RankCircuits.Cash.Proof.azl ℝ q8 q1160)
   let q1368 := RankCircuits.Cash.Proof.node q1160 q1295
   have q1369 := @RankCircuits.Cash.Proof.right0 ℝ _ q1254 q1295 q1187 q1160 q1368 q1367 (@RankCircuits.Cash.Proof.aj ℝ q8 q1160 q1295)
   have q1370 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1369 (@RankCircuits.Cash.Proof.aj ℝ q8 q1368 q1329)
   let q1371 := RankCircuits.Cash.Proof.node q1368 q1329
   have q1372 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1365 q1370 (@RankCircuits.Cash.Proof.aj ℝ q8 q1215 q1371)
   have q1373 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1363 q1372 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1374 := RankCircuits.Cash.Proof.node q1215 q1371
   let q1375 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1357 q1361) q1374
   have q1376 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1373 (@RankCircuits.Cash.Proof.aj ℝ q8 q1349 q1375)
   let q1377 := RankCircuits.Cash.Proof.node q1103 q1297
   have q1378 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q1103 q1297) (@RankCircuits.Cash.Proof.aj ℝ q8 q1377 q1330)
   have q1379 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1349 q1375) (RankCircuits.Cash.Proof.node q1377 q1330)
   have q1380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1376 q1378 q1379
   have q1382 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q763 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q1383 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q818 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q1384 := @RankCircuits.Cash.Proof.both ℝ _ q771 q837 q1252 q1214 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1382 q1383 q35
   have q1385 := @RankCircuits.Cash.Proof.left0 ℝ _ q843 q1026 q1349 RankCircuits.Cash.Proof.z q1026 q1384 (@RankCircuits.Cash.Proof.azl ℝ q8 q1026)
   have q1386 := @RankCircuits.Cash.Proof.left1 ℝ _ q653 q1035 q1349 q1026 (RankCircuits.Cash.Proof.node q653 q1026) q1385 (@RankCircuits.Cash.Proof.aj ℝ q8 q653 q1026)
   have q1387 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q997 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1388 := @RankCircuits.Cash.Proof.right1 ℝ _ q1102 q1183 q1011 RankCircuits.Cash.Proof.z q1102 q1387 (@RankCircuits.Cash.Proof.azr ℝ q8 q1102)
   have q1389 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q169 (⟨0, 4, 0⟩) (⟨0, 56, 0⟩) (⟨0, 60, 0⟩) rfl
   let q1390 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q169
   have q1391 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1388 q1389 (@RankCircuits.Cash.Proof.aj ℝ q8 q1102 q1390)
   have q1392 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1102 q1390) q1374
   have q1393 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1391 q1392
   have q1394 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1386 q1393 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1395 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1386155730563, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1103
   let q1396 := RankCircuits.Cash.Proof.node q1103 (RankCircuits.Cash.Proof.leaf ⟨0, 1386155730563, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1397 := RankCircuits.Cash.Proof.node q683 q1297
   have q1398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1395 (@RankCircuits.Cash.Proof.aj ℝ q8 q683 q1297) (@RankCircuits.Cash.Proof.aj ℝ q8 q1396 q1397)
   let q1399 := RankCircuits.Cash.Proof.node q1396 q1397
   have q1400 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1398 (@RankCircuits.Cash.Proof.aj ℝ q8 q849 q1399)
   let q1401 := RankCircuits.Cash.Proof.node q640 q1330
   have q1402 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q640 q1330) (@RankCircuits.Cash.Proof.aj ℝ q8 q396 q1401)
   have q1403 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q849 q1399) (RankCircuits.Cash.Proof.node q396 q1401)
   have q1404 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1400 q1402 q1403
   have q1405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1394 q1404 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1407 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q9) q1199
   have q1408 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q1407) q1207
   have q1409 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1408 q812
   have q1410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q782) rfl
   have q1411 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q774 q1410 q783
   have q1412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q782) rfl
   have q1413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 4 4 q53) rfl
   have q1414 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1412 q1413 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1415 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q782 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1416 := RankCircuits.Cash.Proof.pre q9 8 RankCircuits.Cash.Proof.eps
   have q1417 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1416)
   let q1418 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1416)
   have q1419 := @RankCircuits.Cash.Proof.aj ℝ q8 q1418 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q782)
   have q1420 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1417 q1415 q1419
   have q1421 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1411 q1414 q1420
   have q1422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q775) rfl
   have q1423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 4 2 q53) rfl
   have q1424 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1422 q1423 (@RankCircuits.Cash.Proof.ajs ℝ _ q803 _)
   let q1425 := RankCircuits.Cash.Proof.pre q9 6 RankCircuits.Cash.Proof.eps
   let q1426 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q1425) q803
   have q1427 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1418 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q782)) q1426
   have q1428 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1421 q1424 q1427
   have q1429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨36, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 2 q53) rfl
   have q1430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q775) rfl
   have q1431 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 4 q53) rfl
   have q1432 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1430 q1431 (@RankCircuits.Cash.Proof.ajs ℝ _ q803 _)
   have q1433 := @RankCircuits.Cash.Proof.ajs ℝ q8 q1426 (RankCircuits.Cash.Proof.leaf ⟨36, 0, 0⟩ q782)
   have q1434 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1432 q1429 q1433
   have q1435 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q782 (⟨2, 0, 0⟩) (⟨36, 0, 0⟩) (⟨38, 0, 0⟩) rfl
   have q1436 := @RankCircuits.Cash.Proof.aj ℝ q8 q1418 (RankCircuits.Cash.Proof.leaf ⟨38, 0, 0⟩ q782)
   have q1437 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1435 q1436
   have q1438 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1425 (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨12, 0, 0⟩) rfl
   have q1439 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q775 (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (⟨12, 0, 0⟩) rfl
   have q1440 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1438 q1439 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1441 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1418 (RankCircuits.Cash.Proof.leaf ⟨38, 0, 0⟩ q782)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q1425)
     (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q775))
   have q1442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1437 q1440 q1441
   have q1443 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1428 q1434 q1442
   have q1444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q791) rfl
   have q1445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 4 3 q53) rfl
   have q1446 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1444 q1445 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q10) rfl
   have q1448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 4 1 q53) rfl
   have q1449 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1447 q1448 (@RankCircuits.Cash.Proof.ajs ℝ _ q809 _)
   let q1450 := RankCircuits.Cash.Proof.pre q9 7 RankCircuits.Cash.Proof.eps
   let q1451 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1450
   let q1452 := RankCircuits.Cash.Proof.node q1451 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q791)
   let q1453 := RankCircuits.Cash.Proof.pre q9 5 RankCircuits.Cash.Proof.eps
   let q1454 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1453) q809
   have q1455 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1446 q1449 (@RankCircuits.Cash.Proof.aj ℝ q8 q1452 q1454)
   have q1456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 3 q53) rfl
   have q1457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 1 q53) rfl
   have q1458 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1456 q1457 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1459 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q791 (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (⟨28, 0, 0⟩) rfl
   have q1460 := @RankCircuits.Cash.Proof.aj ℝ q8 q1451 (RankCircuits.Cash.Proof.leaf ⟨28, 0, 0⟩ q791)
   have q1461 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1459 q1460
   have q1462 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1453 (⟨4, 0, 0⟩) (⟨24, 0, 0⟩) (⟨28, 0, 0⟩) rfl
   have q1463 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨28, 0, 0⟩ q1453) q809
   have q1464 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1462 q1463
   have q1465 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1451 (RankCircuits.Cash.Proof.leaf ⟨28, 0, 0⟩ q791)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨28, 0, 0⟩ q1453) q809)
   have q1466 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1461 q1464 q1465
   have q1467 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1455 q1458 q1466
   have q1468 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1443 q1467 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) (⟨24, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 2 q53) rfl
   have q1470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q791) rfl
   have q1471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 4 q53) rfl
   have q1472 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1470 q1471 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1451)
   have q1473 := @RankCircuits.Cash.Proof.aj ℝ q8 q1452 (RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q1453)
   have q1474 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1472 q1469 q1473
   have q1475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) (⟨24, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 2 q53) rfl
   have q1476 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q10) rfl
   have q1477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 4 q53) rfl
   have q1478 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1476 q1477 (@RankCircuits.Cash.Proof.ajs ℝ _ q809 _)
   have q1479 := @RankCircuits.Cash.Proof.ajs ℝ q8 q1454 (RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q791)
   have q1480 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1478 q1475 q1479
   have q1481 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1453 (⟨24, 0, 0⟩) (⟨4, 0, 0⟩) (⟨28, 0, 0⟩) rfl
   have q1482 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1481 q1463
   have q1483 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1461 q1482 q1465
   have q1484 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1474 q1480 q1483
   have q1485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 3 q53) rfl
   have q1486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 3 1 q53) rfl
   have q1487 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1485 q1486 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 3 q53) rfl
   have q1489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q53) rfl
   have q1490 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1488 q1489 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1491 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q782 (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (⟨32, 0, 0⟩) rfl
   have q1492 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1425) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q775)
   have q1493 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q782) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1425) (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q775))
   have q1494 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1491 q1492 q1493
   have q1495 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1487 q1490 q1494
   have q1496 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1484 q1495 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q1497 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q782 (⟨38, 0, 0⟩) (⟨32, 0, 0⟩) (⟨70, 0, 0⟩) rfl
   have q1498 := @RankCircuits.Cash.Proof.aj ℝ q8 q1418 (RankCircuits.Cash.Proof.leaf ⟨70, 0, 0⟩ q782)
   have q1499 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1497 q1498
   have q1500 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1425 (⟨12, 0, 0⟩) (⟨16, 0, 0⟩) (⟨28, 0, 0⟩) rfl
   have q1501 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q775 (⟨12, 0, 0⟩) (⟨16, 0, 0⟩) (⟨28, 0, 0⟩) rfl
   have q1502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1500 q1501 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1503 := RankCircuits.Cash.Proof.node q1418 (RankCircuits.Cash.Proof.leaf ⟨70, 0, 0⟩ q782)
   let q1504 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨28, 0, 0⟩ q1425) (RankCircuits.Cash.Proof.leaf ⟨28, 0, 0⟩ q775)
   have q1505 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1499 q1502 (@RankCircuits.Cash.Proof.aj ℝ q8 q1503 q1504)
   have q1506 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1450 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
   have q1507 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q791 (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (⟨56, 0, 0⟩) rfl
   have q1508 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1506 q1507 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1509 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1453 (⟨28, 0, 0⟩) (⟨28, 0, 0⟩) (⟨56, 0, 0⟩) rfl
   have q1510 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q10 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
   have q1511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1509 q1510 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1512 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1450) (RankCircuits.Cash.Proof.leaf ⟨56, 0, 0⟩ q791)
   let q1513 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨56, 0, 0⟩ q1453) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q10)
   have q1514 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1508 q1511 (@RankCircuits.Cash.Proof.aj ℝ q8 q1512 q1513)
   let q1515 := RankCircuits.Cash.Proof.node q1503 q1504
   let q1516 := RankCircuits.Cash.Proof.node q1512 q1513
   have q1517 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1505 q1514 (@RankCircuits.Cash.Proof.aj ℝ q8 q1515 q1516)
   have q1518 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1468 q1496 q1517
   have q1519 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1409 q1518
   have q1520 := RankCircuits.Cash.L.linkGiven _ _ _ q1519 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q1082)
   have q1521 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q821 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1522 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q821 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1523 := @RankCircuits.Cash.Proof.left1 ℝ _ q1095 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q821) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q821) RankCircuits.Cash.Proof.z q1095 q1522 (@RankCircuits.Cash.Proof.azr ℝ q8 q1095)
   have q1524 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q817 q1520 q1518 q1521 q1523
   have q1525 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1524)
   have q1526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1083) rfl
   have q1527 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q821) rfl
   let q1528 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q1083
   let q1529 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q821
   have q1530 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1526 q1527 (@RankCircuits.Cash.Proof.aj ℝ q8 q1528 q1529)
   let q1532 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1258
   let q1533 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1532) 1 RankCircuits.Cash.Proof.eps
   let q1534 := RankCircuits.Cash.Proof.node q1271 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1533) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q1535 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q1532
   have q1536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q1258) rfl
   have q1537 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q90 q1266 q1535 q1536 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1271) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1271 _ _ _ _ q1285 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q249
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q1538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1258) rfl
   have q1539 := RankCircuits.Cash.L.posScaleD _ _ _ _ q95 q1538 q1281
   have q1540 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1260 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1541 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1533 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1542 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1541 q154 q35
   have q1543 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1540 q1542 q35
   have q1545 := fun (q1531 : RankCircuits.Cash.L.D q1534 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1537 q1539 (RankCircuits.Cash.L.negD _ _ _ q1543 q1531)
   have q1546 := @RankCircuits.Cash.L.unpackD ℝ q8 q1534 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1545)
   have q1547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1260) rfl
   have q1548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1533) rfl
   have q1549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q147 rfl
   have q1550 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1548 q1549 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1551 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q1260
   let q1552 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q1533
   have q1553 := @RankCircuits.Cash.Proof.aj ℝ q8 q1551 (RankCircuits.Cash.Proof.node q1552 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q1554 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1547 q1550 q1553
   let q1556 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1310)) q737
   have q1557 := @RankCircuits.Cash.Proof.left0 ℝ _ q690 q1322 q175 RankCircuits.Cash.Proof.z q1322 q170 (@RankCircuits.Cash.Proof.azl ℝ q8 q1322)
   have q1558 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q736 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1559 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q690 q1322) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q736) q175 q737 q1322 RankCircuits.Cash.Proof.z q1322 q1557 q1558 (@RankCircuits.Cash.Proof.azr ℝ q8 q1322)
   have q1560 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q730 q85 q1308 q871 (@RankCircuits.Cash.Proof.ajs ℝ q8 q737 q175) q1559
   have q1561 := @RankCircuits.Cash.L.weaken ℝ _ q869 1 3 rfl (RankCircuits.Cash.L.refute _ _ q890)
   have q1562 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1310 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q172 q1562 q35
   have q1564 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1563 q740 q35
   have q1566 := fun (q1555 : RankCircuits.Cash.L.D q1556 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1560 q1561 (RankCircuits.Cash.L.negD _ _ _ q1564 q1555)
   have q1567 := @RankCircuits.Cash.L.unpackD ℝ q8 q1556 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1566)
   have q1568 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q736) rfl
   have q1569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q169) rfl
   have q1570 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1310) rfl
   have q1571 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1569 q1570 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1572 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q1310
   have q1573 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q169) q1572) q746
   have q1574 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1571 q1568 q1573
   have q1575 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1546 q1554) (RankCircuits.Cash.Proof.heqMul _ _ _ q1567 q1574) (@RankCircuits.Cash.Proof.both ℝ _ q1551 _ _ q746 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1572 q1551 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1551 q1572) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q1552 _ q746 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1552 q746) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1576 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1525 q1530) q1575 (@RankCircuits.Cash.Proof.both ℝ _ q1528 q1529 _ _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q1528 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1528 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q1529 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1529 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1578 := RankCircuits.Cash.Proof.pre q404 1 RankCircuits.Cash.Proof.eps
   let q1579 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1578
   let q1580 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1579) 1 RankCircuits.Cash.Proof.eps
   let q1581 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1580
   let q1582 := RankCircuits.Cash.Proof.node q1096 (RankCircuits.Cash.Proof.node q414 q1581)
   have q1583 := @RankCircuits.Cash.L.linkAtom ℝ q8 RankCircuits.Cash.L.Rules.realLaw q1579
   have q1584 := RankCircuits.Cash.Proof.invOther _ _ _ _ (@RankCircuits.Cash.Proof.aliasRewrite ℝ _ q405 _ _ q1519 (@RankCircuits.Cash.Proof.aliasBetween ℝ _ q405 _ _ q1519 (@RankCircuits.Cash.Proof.normAtom ℝ _ q405)))
     (@RankCircuits.Cash.Proof.normAtom ℝ q8 q405) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q406)
   have q1585 := RankCircuits.Cash.L.linkGiven _ _ _ q1584 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q1086)
   have q1586 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1580 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1587 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q413
   have q1588 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1586 (@RankCircuits.Cash.Proof.azr ℝ q8 q1587)
   have q1589 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1094 q1588 (@RankCircuits.Cash.Proof.azl ℝ q8 q1587)
   have q1590 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1583 q1585 q416 q609 (@RankCircuits.Cash.Proof.ajs ℝ q8 q1581 q1096) q1589
   have q1591 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q413 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1592 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1580 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1593 := @RankCircuits.Cash.Proof.both ℝ _ q414 q1581 q1587 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1580) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1591 q1592 q35
   have q1594 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1088 q1593 q35
   have q1598 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1087) rfl
   have q1599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q413) rfl
   have q1600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1580) rfl
   let q1601 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q413
   let q1602 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q1580
   have q1603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1599 q1600 (@RankCircuits.Cash.Proof.aj ℝ q8 q1601 q1602)
   let q1604 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q1087
   have q1605 := @RankCircuits.Cash.Proof.aj ℝ q8 q1604 (RankCircuits.Cash.Proof.node q1601 q1602)
   have q1606 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1598 q1603 q1605
   let q1608 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q988
   let q1609 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1608 q690) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q667)
   have q1610 := @RankCircuits.Cash.Proof.left1 ℝ _ q1608 q690 q175 RankCircuits.Cash.Proof.z q1608 q170 (@RankCircuits.Cash.Proof.azr ℝ q8 q1608)
   have q1611 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q667 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1612 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1608 q690) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q667) q175 q668 q1608 RankCircuits.Cash.Proof.z q1608 q1610 q1611 (@RankCircuits.Cash.Proof.azr ℝ q8 q1608)
   have q1613 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q661 q85 q987 q879 (@RankCircuits.Cash.Proof.ajs ℝ q8 q668 q175) q1612
   have q1614 := @RankCircuits.Cash.L.weaken ℝ _ q877 1 3 rfl (RankCircuits.Cash.L.refute _ _ q884)
   have q1616 := fun (q1607 : RankCircuits.Cash.L.D q1609 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1613 q1614 q1607
   have q1617 := @RankCircuits.Cash.L.unpackD ℝ q8 q1609 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1616)
   have q1618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q667) rfl
   have q1619 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q988) (@Eq.refl Bool true)
   have q1620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q169) rfl
   let q1621 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q169
   have q1622 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1619 q1620 (@RankCircuits.Cash.Proof.aj ℝ q8 q992 q1621)
   let q1623 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q667
   have q1624 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q992 q1621) q1623
   have q1625 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1622 q1618 q1624
   have q1628 := fun (q1626 : RankCircuits.Cash.L.D q918 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q859 q860 q911 q916 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q8 q858) (@RankCircuits.Cash.L.topD ℝ q8 q857)
     (RankCircuits.Cash.L.packD _ _ q909) q1626 rfl
   have q1629 := @RankCircuits.Cash.L.unpackD ℝ q8 q918 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1628)
   have q1630 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q914) (@Eq.refl Bool true)
   have q1631 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q912) (@Eq.refl Bool true)
   let q1632 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q914
   let q1633 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q912
   have q1634 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1630 q1631 (@RankCircuits.Cash.Proof.aj ℝ q8 q1632 q1633)
   have q1635 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1617 q1625) (RankCircuits.Cash.Proof.heqMul _ _ _ q1629 q1634) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1623 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q1632 q1633 q1623 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1623 q1632) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1633)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1637 := RankCircuits.Cash.L.posScaleD _ _ _ _ q92 q420 (@RankCircuits.Cash.L.topD ℝ q8 q412)
   have q1642 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q266) rfl
   have q1643 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q410) rfl
   have q1644 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1642 q1643 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1647 := RankCircuits.Cash.Proof.node q1623 q1632
   let q1648 := RankCircuits.Cash.Proof.node q1602 q1633
   have q1649 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q1602 q1633) (@RankCircuits.Cash.Proof.aj ℝ q8 q1601 q1648)
   let q1650 := RankCircuits.Cash.Proof.node q1604 q1647
   let q1651 := RankCircuits.Cash.Proof.node q1601 q1648
   have q1652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q1604 q1647) q1649 (@RankCircuits.Cash.Proof.aj ℝ q8 q1650 q1651)
   let q1653 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q266
   let q1654 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q410
   let q1655 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1653 q1654) q992
   have q1656 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1655 q1621) (RankCircuits.Cash.Proof.node q1650 q1651)
   have q1657 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1652 q1656
   have q1659 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q169 (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨0, 5, 1⟩) rfl
   let q1660 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 1⟩ q169
   have q1661 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1659 (@RankCircuits.Cash.Proof.aj ℝ q8 q1528 q1660)
   let q1662 := RankCircuits.Cash.Proof.node q1528 q1660
   let q1663 := RankCircuits.Cash.Proof.node q1551 q1572
   have q1664 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1661 (@RankCircuits.Cash.Proof.aj ℝ q8 q1662 q1663)
   have q1665 := @RankCircuits.Cash.Proof.aj ℝ q8 q1655 (RankCircuits.Cash.Proof.node q1662 q1663)
   have q1666 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1664 q1665
   have q1667 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1604
   let q1668 := RankCircuits.Cash.Proof.node q1604 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1669 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1667 (@RankCircuits.Cash.Proof.aj ℝ q8 q1668 q1647)
   let q1670 := RankCircuits.Cash.Proof.node q1529 (RankCircuits.Cash.Proof.node q1552 q746)
   let q1671 := RankCircuits.Cash.Proof.node q1668 q1647
   have q1672 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1669 (@RankCircuits.Cash.Proof.aj ℝ q8 q1670 q1671)
   have q1673 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1670 q1671) q1651
   have q1674 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1672 q1673
   have q1675 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1666 q1674 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1677 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
   have q1678 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q1679 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1680 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1678 q1679
   have q1681 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q90 q1680)
   have q1682 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1678 q154 q35
   have q1683 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q53 rfl
   have q1684 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q147 rfl
   have q1685 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1683 q1684 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1686 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1677 q1685 (RankCircuits.Cash.L.negD _ _ 1 q1682 q1681)
   have q1687 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q1688 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q138 q1687 q35
   have q1689 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q1688 q1686)
   have q1690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24020248738570842879, 0, 199999999⟩) (⟨0, 24020248738570842879, 199999999⟩) q53 rfl
   have q1691 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨24020248738570842879, 0, 199999999⟩) (⟨693077875281, 0, 3⟩) q147 rfl
   have q1692 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1690 q1691 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1693 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1689 q258 q1692
   have q1694 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q4))
   have q1695 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q593 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1696 := @RankCircuits.Cash.Proof.aj ℝ q8 q597 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q268)
   have q1697 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q589 q1695) (RankCircuits.Cash.Proof.normNeg _ _ _ q281 q386) q1696
   have q1698 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1697 q1694
   have q1699 := RankCircuits.Cash.L.negD _ _ 4 (@RankCircuits.Cash.Proof.both ℝ _ q597 _ _ q269 _ _ _ q594 q284 q35) (RankCircuits.Cash.L.packD _ _ q1698)
   have q1700 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q593) q269) RankCircuits.Cash.Proof.Kind.eq q1699
   have q1701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q593) rfl
   have q1702 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q268) rfl
   let q1703 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q593
   let q1704 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q268
   have q1705 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1701 q1702 (@RankCircuits.Cash.Proof.aj ℝ q8 q1703 q1704)
   have q1706 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1693 (RankCircuits.Cash.Proof.heqMul _ _ _ q1700 q1705) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1703 q1704 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q1703) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1704) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1709 := fun (q1707 : RankCircuits.Cash.L.D q176 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q89 q85 q168 q171 _ _ 4 3 (@RankCircuits.Cash.L.topD ℝ q8 q88) (@RankCircuits.Cash.L.topD ℝ q8 q84)
     (RankCircuits.Cash.L.packD _ _ q166) (@RankCircuits.Cash.L.negD ℝ _ q176 _ 3 q174 q1707) rfl
   have q1710 := @RankCircuits.Cash.L.unpackD ℝ q8 q176 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1709)
   have q1711 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 1⟩) (⟨125, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q169) rfl
   have q1712 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 1⟩) (⟨0, 125, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q149) rfl
   have q1713 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1711 q1712 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1714 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q1313 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1715 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1313 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1716 := @RankCircuits.Cash.Proof.left1 ℝ _ q915 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1313) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1313) RankCircuits.Cash.Proof.z q915 q1715 (@RankCircuits.Cash.Proof.azr ℝ q8 q915)
   have q1717 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1309 q859 q863 q1714 q1716
   have q1718 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1717)
   have q1719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q914) rfl
   have q1720 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1313) rfl
   let q1721 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q914
   let q1722 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q1313
   have q1723 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1719 q1720 (@RankCircuits.Cash.Proof.aj ℝ q8 q1721 q1722)
   have q1724 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1710 q1713) (RankCircuits.Cash.Proof.heqMul _ _ _ q1718 q1723) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q1721 q1722 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1722) (@RankCircuits.Cash.Proof.aj ℝ _ q1721 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q1725 := RankCircuits.Cash.Proof.leaf ⟨125, 0, 1⟩ q169
   let q1726 := RankCircuits.Cash.Proof.node q1725 q1703
   have q1727 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 24020248738570842879, 199999999⟩ RankCircuits.Cash.Proof.eps) q1726
   have q1728 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q1703 q1725) q1727
   have q1729 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨693077875281, 0, 3⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1721
   let q1730 := RankCircuits.Cash.Proof.node q1704 q1722
   let q1731 := RankCircuits.Cash.Proof.leaf ⟨0, 125, 1⟩ q149
   have q1732 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q1704 q1722) (@RankCircuits.Cash.Proof.aj ℝ q8 q1730 q1731)
   let q1733 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨693077875281, 0, 3⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1721
   let q1734 := RankCircuits.Cash.Proof.node q1730 q1731
   have q1735 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1729 q1732 (@RankCircuits.Cash.Proof.aj ℝ q8 q1733 q1734)
   have q1736 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24020248738570842879, 199999999⟩ RankCircuits.Cash.Proof.eps) q1726) (RankCircuits.Cash.Proof.node q1733 q1734)
   have q1737 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1728 q1735 q1736
   have q1738 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1706 q1724 q1737
   have q1740 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q1741 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1740 (@RankCircuits.Cash.Proof.azl ℝ q8 q151)
   have q1744 := fun (q1739 : RankCircuits.Cash.L.D q157 1) => have q1742 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q146 q153 (@RankCircuits.Cash.L.negD ℝ _ q157 _ 1 q156 q1739) :);
     (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q89 q111 q113 q1741 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q8 q88) q116 q145 q1742 (@Eq.refl Bool true) :)
   have q1745 := RankCircuits.Cash.L.negD _ _ _ q156 (RankCircuits.Cash.L.refute _ _ q1744)
   have q1746 := @RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 39⟩ q149)) RankCircuits.Cash.Proof.Kind.ge q1745
   have q1747 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨2500, 0, 0⟩) rfl
   have q1748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2500, 0, 0⟩) (⟨0, 2500, 0⟩) q147 rfl
   have q1749 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨2500, 0, 0⟩) (⟨125, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q149) rfl
   have q1750 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1748 q1749 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1751 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1746 q1747 q1750
   let q1753 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1533
   let q1754 := RankCircuits.Cash.Proof.node q1753 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1580)
   have q1755 := RankCircuits.Cash.L.posScaleD _ _ _ _ q95 q1538 (@RankCircuits.Cash.L.topD ℝ q8 q1277)
   have q1758 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q8 q405)
   have q1764 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q782 (⟨70, 0, 0⟩) (⟨0, 70, 0⟩) rfl
   have q1765 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1416 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1766 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q138 q1765 q35
   have q1767 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1766 q1764 q35
   have q1768 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1425 (⟨28, 0, 0⟩) (⟨0, 28, 0⟩) rfl
   have q1769 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q775 (⟨28, 0, 0⟩) (⟨0, 28, 0⟩) rfl
   have q1770 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1768 q1769 q35
   have q1771 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1767 q1770 q35
   have q1772 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1450 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q1773 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q791 (⟨56, 0, 0⟩) (⟨0, 56, 0⟩) rfl
   have q1774 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1772 q1773 q35
   have q1775 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1453 (⟨56, 0, 0⟩) (⟨0, 56, 0⟩) rfl
   have q1776 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q10 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q1777 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1775 q1776 q35
   have q1778 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1774 q1777 q35
   have q1779 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1771 q1778 q35
   have q1780 := RankCircuits.Cash.Proof.normNeg _ _ _ q1519 q1779
   have q1781 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q8) q1780 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   have q1787 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q138 (@RankCircuits.Cash.Proof.azl ℝ q8 q11)
   have q1790 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q8 q23)
   have q1796 := @RankCircuits.Cash.Rules.natNonneg ℝ q8 ((Stage.e p).d)
   have q1797 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q22 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q22) q36 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q1796
   have q1798 := RankCircuits.Cash.L.negD _ _ 5 q48 (RankCircuits.Cash.L.packD _ _ q1797)
   have q1799 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q46 q47 q1798
   have q1802 := fun (q1795 : q23 < 0) => have q1800 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 q1795 :); have q1801 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q1800) q1799 :);
     (RankCircuits.Cash.L.botD _ q1801 :)
   have q1803 := fun (q1789 : RankCircuits.Cash.L.D q32 2) => have q1794 := (fun (q1791 : 0 ≤ q24) => have q1792 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q37 q1791 :);
     have q1793 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q1792) q1789 :); (RankCircuits.Cash.L.botD _ q1793 :) :); (Or.elim q1790 q1794 q1802 :)
   have q1805 := fun (q1788 : RankCircuits.Cash.L.D q11 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q20 q29 q237 q241 _ _ 5 _ q1788 (RankCircuits.Cash.L.refute _ _ q1803) (RankCircuits.Cash.L.negD _ _ 6 q236 q234) q242 rfl
   have q1806 := RankCircuits.Cash.L.negD _ _ 1 q138 (RankCircuits.Cash.L.packD _ _ q18)
   have q1808 := fun (q1786 : RankCircuits.Cash.L.D q12 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q20 (RankCircuits.Cash.L.linkNeg _ _ _ q16 q138) q1787 (@RankCircuits.Cash.Proof.azr ℝ q8 q240) _ 2 _ _
     (RankCircuits.Cash.L.refute _ _ q1805) q1806 q1786 (@RankCircuits.Cash.L.topD ℝ q8 q240) rfl
   have q1810 := fun (q1785 : RankCircuits.Cash.L.D q814 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1207 _ _ _ (RankCircuits.Cash.L.refute _ _ q1808) (RankCircuits.Cash.L.refute _ _ q1808) q1785 rfl
   have q1812 := fun (q1784 : RankCircuits.Cash.L.D q816 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q812 _ _ _ (RankCircuits.Cash.L.refute _ _ q1810) (RankCircuits.Cash.L.refute _ _ q1810) q1784 rfl
   have q1814 := fun (q1783 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q1515 q1516) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1518 _ _ _ (RankCircuits.Cash.L.refute _ _ q1812)
     (RankCircuits.Cash.L.refute _ _ q1812) q1783 rfl
   have q1815 := RankCircuits.Cash.L.negD _ _ _ q1779 (RankCircuits.Cash.L.refute _ _ q1814)
   have q1817 := fun (q1763 : q405 ≤ 0) => have q1782 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1781 q1763 :); have q1816 := (RankCircuits.Cash.L.intersect _ 5 2
     (RankCircuits.Cash.L.packD _ _ q1782) q1815 :); (RankCircuits.Cash.L.botD _ q1816 :)
   have q1818 := fun (q1757 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q407) 6) => have q1762 := (fun (q1759 : 0 < q406) => have q1760 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
     (@RankCircuits.Cash.Proof.normSub ℝ _ q406 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q406) q36 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q1759 :); have q1761 := (RankCircuits.Cash.L.intersect _ 1 _
     (RankCircuits.Cash.L.packD _ _ q1760) q1757 :); (RankCircuits.Cash.L.botD _ q1761 :) :); (Or.elim (And.left (And.right q1758)) q1762 q1817 :)
   have q1821 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 3⟩) rfl
   have q1822 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 2) (@Eq.trans ℝ _ _ q1259 (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q6) (@RankCircuits.Cash.Proof.normMul ℝ _ _ q324 q1145 q333 q1259
     (@RankCircuits.Cash.Proof.normMul ℝ _ _ q4 _ _ q1145 (@RankCircuits.Cash.Proof.normNat ℝ q8 2) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q1150) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q324) q1268)) q1536
   have q1823 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1578 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1824 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q404) q1823
   have q1825 := @RankCircuits.Cash.Proof.aj ℝ q8 q1532 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1578)
   have q1826 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1822 q1824 q1825
   have q1827 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1826 (And.right (@R_rule p (r f)))
   have q1828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1258) rfl
   have q1829 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1578) rfl
   have q1830 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1828 q1829 (@RankCircuits.Cash.Proof.aj ℝ _ q1277 _)
   have q1831 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q1821 q1830 (RankCircuits.Cash.L.packD _ _ q1827)
   have q1832 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1578) rfl
   have q1833 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1538 q1832 q1825
   have q1834 := RankCircuits.Cash.L.posScaleD _ _ _ _ q95 q1833 q1831
   have q1835 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1578 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1836 := @RankCircuits.Cash.Proof.left1 ℝ _ q1532 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1578) q1579 RankCircuits.Cash.Proof.z q1532 q1835 (@RankCircuits.Cash.Proof.azr ℝ q8 q1532)
   have q1837 := @RankCircuits.Cash.Proof.left1 ℝ _ q1753 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1580) q1581 RankCircuits.Cash.Proof.z q1753 q1586 (@RankCircuits.Cash.Proof.azr ℝ q8 q1753)
   have q1841 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1533) rfl
   have q1842 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1580) rfl
   have q1843 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1841 q1842 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1846 := RankCircuits.Cash.Proof.node q375 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1261) q917)
   have q1847 := @RankCircuits.Cash.L.weaken ℝ _ q327 1 3 rfl (RankCircuits.Cash.L.refute _ _ q977)
   have q1849 := fun (q1845 : RankCircuits.Cash.L.D q1846 3) => RankCircuits.Cash.L.orClash _ _ _ _ (@RankCircuits.Cash.L.prodLinked ℝ _ _ q857 q333 q327 _ q1262 q375 _ q1846 q860 q1265 q364 q329 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1262)
     (@RankCircuits.Cash.Proof.left1 ℝ _ q375 _ _ _ q375 (@RankCircuits.Cash.Proof.both ℝ _ _ q917 q1262 _ _ _ _ q1269 q913 q35) (@RankCircuits.Cash.Proof.azr ℝ _ q375))) q1847 q1845
   have q1850 := @RankCircuits.Cash.L.unpackD ℝ q8 q1846 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1849)
   have q1851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q367) rfl
   have q1852 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q1261) rfl
   have q1853 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q912) rfl
   let q1854 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q1261
   let q1855 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q912
   have q1856 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1852 q1853 (@RankCircuits.Cash.Proof.aj ℝ q8 q1854 q1855)
   let q1857 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q367
   have q1858 := @RankCircuits.Cash.Proof.aj ℝ q8 q1857 (RankCircuits.Cash.Proof.node q1854 q1855)
   have q1859 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1851 q1856 q1858
   have q1861 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 2500, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1854
   let q1862 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q1533
   let q1863 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2500, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1854
   have q1864 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1861 (@RankCircuits.Cash.Proof.aj ℝ q8 q1862 q1863)
   let q1865 := RankCircuits.Cash.Proof.leaf ⟨125, 0, 1⟩ q149
   let q1866 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q1580) q1855
   let q1867 := RankCircuits.Cash.Proof.node q1862 q1863
   let q1868 := RankCircuits.Cash.Proof.node q1865 q1866
   have q1869 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1864 (@RankCircuits.Cash.Proof.aj ℝ q8 q1865 q1866) (@RankCircuits.Cash.Proof.aj ℝ q8 q1867 q1868)
   have q1870 := @RankCircuits.Cash.Proof.aj ℝ q8 q1857 (RankCircuits.Cash.Proof.node q1867 q1868)
   have q1871 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1869 q1870
   have q1873 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨693077875281, 0, 3⟩)
     (⟨0, 2500, 0⟩) (⟨693077865281, 0, 3⟩) rfl
   let q1874 := RankCircuits.Cash.Proof.node q1721 q1854
   have q1875 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨693077865281, 0, 3⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1874
   have q1876 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1873 (@RankCircuits.Cash.Proof.aj ℝ q8 q1721 q1854) q1875
   let q1877 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨693077865281, 0, 3⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1874
   have q1878 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1876 (@RankCircuits.Cash.Proof.aj ℝ q8 q1862 q1877)
   have q1879 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q149 (⟨0, 125, 1⟩) (⟨125, 0, 1⟩) rfl
   have q1880 := @RankCircuits.Cash.Proof.right0 ℝ _ q1865 q1866 q1731 RankCircuits.Cash.Proof.z q1866 q1879 (@RankCircuits.Cash.Proof.azl ℝ q8 q1866)
   let q1881 := RankCircuits.Cash.Proof.node q1730 q1866
   have q1882 := @RankCircuits.Cash.Proof.left1 ℝ _ q1730 q1731 q1868 q1866 q1881 q1880 (@RankCircuits.Cash.Proof.aj ℝ q8 q1730 q1866)
   let q1883 := RankCircuits.Cash.Proof.node q1862 q1877
   have q1884 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1878 q1882 (@RankCircuits.Cash.Proof.aj ℝ q8 q1883 q1881)
   have q1885 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 24020248738570842879, 199999999⟩ RankCircuits.Cash.Proof.eps) q1857
   let q1886 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24020248738570842879, 199999999⟩ RankCircuits.Cash.Proof.eps) q1857
   have q1887 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1885 (@RankCircuits.Cash.Proof.aj ℝ q8 q1886 q1726)
   have q1888 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1886 q1726) (RankCircuits.Cash.Proof.node q1883 q1881)
   have q1889 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1887 q1884 q1888
   have q1891 := @RankCircuits.Cash.Proof.ajs ℝ q8 q1653 (RankCircuits.Cash.Proof.leaf ⟨0, 24020248738570842879, 199999999⟩ RankCircuits.Cash.Proof.eps)
   let q1892 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24020248738570842879, 199999999⟩ RankCircuits.Cash.Proof.eps) q1653
   have q1893 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1891 (@RankCircuits.Cash.Proof.aj ℝ q8 q1892 q1654)
   let q1894 := RankCircuits.Cash.Proof.node q1892 q1654
   let q1895 := RankCircuits.Cash.Proof.node q1857 q992
   have q1896 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1893 (@RankCircuits.Cash.Proof.ajs ℝ q8 q992 q1857) (@RankCircuits.Cash.Proof.aj ℝ q8 q1894 q1895)
   have q1897 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q169 (⟨0, 5, 1⟩) (⟨125, 0, 1⟩) (⟨60, 0, 0⟩) rfl
   let q1898 := RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q169
   have q1899 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1897 (@RankCircuits.Cash.Proof.aj ℝ q8 q1528 q1898)
   let q1900 := RankCircuits.Cash.Proof.node q1703 q1551
   have q1901 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q1551 q1703) (@RankCircuits.Cash.Proof.aj ℝ q8 q1900 q1572)
   let q1902 := RankCircuits.Cash.Proof.node q1528 q1898
   let q1903 := RankCircuits.Cash.Proof.node q1900 q1572
   have q1904 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1899 q1901 (@RankCircuits.Cash.Proof.aj ℝ q8 q1902 q1903)
   have q1905 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1894 q1895) (RankCircuits.Cash.Proof.node q1902 q1903)
   have q1906 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1896 q1904 q1905
   have q1907 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 7⟩)
     (⟨693077865281, 0, 3⟩) (⟨1386155730563, 0, 7⟩) rfl
   have q1908 := @RankCircuits.Cash.Proof.aj ℝ q8 q1604 (RankCircuits.Cash.Proof.leaf ⟨1386155730563, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1909 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1907 q1908
   have q1910 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q914 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1911 := @RankCircuits.Cash.Proof.left1 ℝ _ q1623 q1632 q1721 RankCircuits.Cash.Proof.z q1623 q1910 (@RankCircuits.Cash.Proof.azr ℝ q8 q1623)
   let q1912 := RankCircuits.Cash.Proof.node q1623 q1854
   have q1913 := @RankCircuits.Cash.Proof.right0 ℝ _ q1721 q1854 q1647 q1623 q1912 q1911 (@RankCircuits.Cash.Proof.aj ℝ q8 q1623 q1854)
   let q1914 := RankCircuits.Cash.Proof.node q1604 (RankCircuits.Cash.Proof.leaf ⟨1386155730563, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1915 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1909 q1913 (@RankCircuits.Cash.Proof.aj ℝ q8 q1914 q1912)
   have q1916 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1533 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1917 := @RankCircuits.Cash.Proof.left0 ℝ _ q1552 q746 q1862 RankCircuits.Cash.Proof.z q746 q1916 (@RankCircuits.Cash.Proof.azl ℝ q8 q746)
   let q1918 := RankCircuits.Cash.Proof.node q1529 q746
   have q1919 := @RankCircuits.Cash.Proof.left1 ℝ _ q1529 (RankCircuits.Cash.Proof.node q1552 q746) q1862 q746 q1918 q1917 (@RankCircuits.Cash.Proof.aj ℝ q8 q1529 q746)
   let q1920 := RankCircuits.Cash.Proof.node q1914 q1912
   have q1921 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1919 q1915 (@RankCircuits.Cash.Proof.aj ℝ q8 q1918 q1920)
   let q1922 := RankCircuits.Cash.Proof.node q1601 q1722
   have q1923 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q1601 q1722) (@RankCircuits.Cash.Proof.aj ℝ q8 q1704 q1922)
   have q1924 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1580 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1925 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q912 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1926 := @RankCircuits.Cash.Proof.both ℝ _ q1602 q1633 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q1580) q1855 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1924 q1925 q35
   let q1927 := RankCircuits.Cash.Proof.node q1704 q1922
   have q1928 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1923 q1926 (@RankCircuits.Cash.Proof.azr ℝ q8 q1927)
   have q1929 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q1918 q1920) q1927
   have q1930 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1921 q1928 q1929
   have q1931 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1906 q1930 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1933 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨24020248738570842879, 0, 199999999⟩) (⟨0, 24020248738570842879, 199999999⟩) rfl
   have q1934 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q266 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1935 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1933 q1934 q35
   have q1936 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q410 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1937 := @RankCircuits.Cash.Proof.both ℝ _ q646 q643 q1892 q1654 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1935 q1936 q35
   have q1938 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q367 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1939 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1938 q990 q35
   have q1940 := @RankCircuits.Cash.Proof.both ℝ _ q653 q1026 q1894 q1895 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1937 q1939 q35
   have q1941 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1083 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1942 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q169 (⟨0, 60, 0⟩) (⟨60, 0, 0⟩) rfl
   have q1943 := @RankCircuits.Cash.Proof.both ℝ _ q1102 q1390 q1528 q1898 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1941 q1942 q35
   have q1944 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q593 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1945 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1260 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1946 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1944 q1945 q35
   have q1947 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1310 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q1948 := @RankCircuits.Cash.Proof.both ℝ _ q1368 q1329 q1900 q1572 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1946 q1947 q35
   have q1949 := @RankCircuits.Cash.Proof.left1 ℝ _ q1215 q1371 q1903 RankCircuits.Cash.Proof.z q1215 q1948 (@RankCircuits.Cash.Proof.azr ℝ q8 q1215)
   have q1950 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q1102 q1390) q1374 q1902 q1903 RankCircuits.Cash.Proof.z q1215 q1215 q1943 q1949 (@RankCircuits.Cash.Proof.azl ℝ q8 q1215)
   have q1951 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1940 q1950 (@RankCircuits.Cash.Proof.azl ℝ q8 q1215)
   have q1952 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q821 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q1953 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q736 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q1954 := @RankCircuits.Cash.Proof.both ℝ _ q838 q753 q1529 q746 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1952 q1953 q35
   have q1955 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q667 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1956 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1261 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1957 := @RankCircuits.Cash.Proof.both ℝ _ q683 q1297 q1623 q1854 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1955 q1956 q35
   have q1958 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1087 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q1959 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1386155730563, 7⟩)
     (⟨1386155730563, 0, 7⟩) rfl
   have q1960 := @RankCircuits.Cash.Proof.both ℝ _ q1103 (RankCircuits.Cash.Proof.leaf ⟨0, 1386155730563, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1604 (RankCircuits.Cash.Proof.leaf ⟨1386155730563, 0, 7⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1958 q1959 q35
   have q1961 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1960 q1957 q35
   have q1962 := @RankCircuits.Cash.Proof.both ℝ _ q849 q1399 q1918 q1920 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1954 q1961 q35
   have q1963 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q268 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1964 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q413 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q1965 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q1313 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q1966 := @RankCircuits.Cash.Proof.both ℝ _ q640 q1330 q1601 q1722 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1964 q1965 q35
   have q1967 := @RankCircuits.Cash.Proof.both ℝ _ q396 q1401 q1704 q1922 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1963 q1966 q35
   have q1968 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q849 q1399) (RankCircuits.Cash.Proof.node q396 q1401)
     (RankCircuits.Cash.Proof.node q1918 q1920) q1927 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1962 q1967 q35
   have q1969 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1951 q1968 (@RankCircuits.Cash.Proof.azr ℝ q8 q1215)
   have q1971 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1973 := fun (q1 : ¬q2 * (q3 / q4) ≤ q5 / q6) => have q363 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q362 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q379 := (fun
     (q320 : RankCircuits.Cash.L.D q321 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q322 q364 q366 q371 _ _ 1 7 q320 (RankCircuits.Cash.L.refute _ _ q354) (RankCircuits.Cash.L.packD _ _ q363) q377 (@Eq.refl Bool true) :);
     have q381 := (fun (q290 : RankCircuits.Cash.L.D q292 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q358 _ _ _ q290 (RankCircuits.Cash.L.refute _ _ q319) (RankCircuits.Cash.L.refute _ _ q379) (@Eq.refl Bool true) :);
     have q383 := (fun (q289 : RankCircuits.Cash.L.D q273 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q358 _ _ _ (RankCircuits.Cash.L.refute _ _ q381) q289 (RankCircuits.Cash.L.refute _ _ q379) (@Eq.refl Bool true) :);
     have q384 := (@RankCircuits.Cash.L.weaken ℝ _ q273 1 3 rfl (RankCircuits.Cash.L.refute _ _ q383) :); have q391 := (fun (q263 : RankCircuits.Cash.L.D q276 3) => RankCircuits.Cash.L.orClash _ _ _ _ q288 q384
     (RankCircuits.Cash.L.negD _ _ _ q389 q263) :); have q392 := (@RankCircuits.Cash.L.unpackD ℝ q8 q276 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q391) :);
     have q402 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q262 (RankCircuits.Cash.Proof.heqMul _ _ _ q392 q401) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q399 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q399)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q607 := (fun (q423 : RankCircuits.Cash.L.D q265 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q280 _ _ _ q423
     (RankCircuits.Cash.L.refute _ _ q605) (RankCircuits.Cash.L.refute _ _ q383) rfl :); have q631 := (fun (q421 : RankCircuits.Cash.L.D q412 6) => have q422 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q92 q420 q421 :);
     (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q417 q277 q624 q625 _ _ 5 7 q422 (RankCircuits.Cash.L.refute _ _ q607) (RankCircuits.Cash.L.negD _ _ 6 q623 q621) q629 (@Eq.refl Bool true) :) :);
     have q632 := (@RankCircuits.Cash.L.weaken ℝ _ q412 1 3 rfl (RankCircuits.Cash.L.refute _ _ q631) :); have q633 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q92 q420 q632 :); have q635 := (fun (q403 : RankCircuits.Cash.L.D q415 3) =>
     RankCircuits.Cash.L.orClash _ _ _ _ q419 q633 q403 :); have q636 := (@RankCircuits.Cash.L.unpackD ℝ q8 q415 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q635) :);
     have q656 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q402 (RankCircuits.Cash.Proof.heqMul _ _ _ q636 q645) q655 :); have q686 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q656
     (RankCircuits.Cash.Proof.heqMul _ _ _ q680 q685) (@RankCircuits.Cash.Proof.both ℝ _ q653 _ _ q683 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q653 _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q650 q683 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q683) (@RankCircuits.Cash.Proof.aj ℝ _ _ q650)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q979 := (fun (q853 : RankCircuits.Cash.L.D q376 5) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q322 q364 q366 q371 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q8 q321) (RankCircuits.Cash.L.refute _ _ q977) (RankCircuits.Cash.L.packD _ _ q363)
     (@RankCircuits.Cash.L.negD ℝ _ q376 _ 5 q374 q853) rfl :); have q980 := (RankCircuits.Cash.L.negD _ _ _ q374 (RankCircuits.Cash.L.refute _ _ q979) :); have q981 := (@RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q367) q370) RankCircuits.Cash.Proof.Kind.gt q980 :); have q986 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q981 q982 q985 :); have q1002 := (@RankCircuits.Cash.L.weaken ℝ _ q321 1 3 rfl
     (RankCircuits.Cash.L.refute _ _ q379) :); have q1004 := (fun (q996 : RankCircuits.Cash.L.D q999 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1001 q1002 q996 :);
     have q1005 := (@RankCircuits.Cash.L.unpackD ℝ q8 q999 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1004) :); have q1021 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q995
     (RankCircuits.Cash.Proof.heqMul _ _ _ q1005 q1014) q1020 :); have q1032 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q986 q1021 q1031 :);
     have q1043 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q852 q1032 q1042 :);
     have q1056 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q686 q1043 q1055 :); have q1134 := (fun (q1106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q997) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1000 (@RankCircuits.Cash.L.ratio ℝ _ _ _ _ _ _ _ _ q16 q90 q657 q92
     (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q53 (@Eq.refl Bool true)) q249) q1108 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _
     (RankCircuits.Cash.L.refute _ _ q381) q1111 q1132 q1106 rfl :); have q1137 := (RankCircuits.Cash.L.negD _ _ _ q1136 (RankCircuits.Cash.L.refute _ _ q1134) :); have q1138 := (@RankCircuits.Cash.L.unpackD ℝ q8
     (RankCircuits.Cash.Proof.node q998 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q1137 :); have q1142 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1138 q982 q1141 :);
     have q1143 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1105 q1142 (@RankCircuits.Cash.Proof.both ℝ _ _ q1103 _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q1079 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1079)) (@RankCircuits.Cash.Proof.aj ℝ _ q1103 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q1196 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1143 q1182 q1195 :);
     have q1381 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1196 q1354 q1380 :);
     have q1406 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1056 q1381 q1405 :); have q1596 := (fun (q1577 : RankCircuits.Cash.L.D q1582 3) =>
     RankCircuits.Cash.L.orClash _ _ _ _ q1590 q632 (RankCircuits.Cash.L.negD _ _ _ q1594 q1577) :); have q1597 := (@RankCircuits.Cash.L.unpackD ℝ q8 q1582 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1596) :);
     have q1639 := (fun (q1636 : RankCircuits.Cash.L.D q628 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q417 q277 q624 q625 _ _ 5 2 q1637 (RankCircuits.Cash.L.refute _ _ q607) (RankCircuits.Cash.L.negD _ _ 6 q623 q621)
     (@RankCircuits.Cash.L.negD ℝ _ q628 _ 1 q627 q1636) rfl :); have q1640 := (RankCircuits.Cash.L.negD _ _ _ q627 (RankCircuits.Cash.L.refute _ _ q1639) :); have q1641 := (@RankCircuits.Cash.L.unpackD ℝ q8 (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q266) q411) RankCircuits.Cash.Proof.Kind.ge q1640 :); have q1645 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1641 q982 q1644 :);
     have q1646 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1635 q1645 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q992 q1621 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q992 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1621)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q1658 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _
     (RankCircuits.Cash.Proof.heqMul _ _ _ q1597 q1606) q1646 q1657 :); have q1676 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1576 q1658 q1675 :); have q1820 := (fun
     (q1756 : RankCircuits.Cash.L.D q1579 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q609 _ _ _ q1756 (RankCircuits.Cash.L.refute _ _ q1818) (RankCircuits.Cash.L.refute _ _ q631) rfl :); have q1839 := (fun
     (q1752 : RankCircuits.Cash.L.D q1754 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1535 q1583 q1836 q1837 _ _ _ _ q1755 (RankCircuits.Cash.L.refute _ _ q1820) q1834 q1752 (@Eq.refl Bool true) :);
     have q1840 := (@RankCircuits.Cash.L.unpackD ℝ q8 q1754 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q1839) :); have q1844 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1840 q982 q1843 :);
     have q1860 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1844 (RankCircuits.Cash.Proof.heqMul _ _ _ q1850 q1859) (@RankCircuits.Cash.Proof.right1 ℝ _ q1857 _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1854 q1855 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1854) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1855) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1857 _)) :);
     have q1872 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q1751 q1860 q1871 :);
     have q1890 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1738 q1872 q1889 :);
     have q1932 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1676 q1890 q1931 :);
     have q1970 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1406 q1932 q1969 :);
     have q1972 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q247 q1970 q1971 :); (RankCircuits.Cash.Proof.hfalse q1972 :)
   exact Classical.byContradiction q1973)

set_option maxHeartbeats 4000000 in
/-- Length on head nearly enough for full target. -/
theorem head_stake : stake (scene f.t) ≤ stake f.head + 1/(p.A:ℝ)^30 := by
  have c : Close (1/(p.A:ℝ)^35) (stake f.head) (stake (scene f.t)) := by
    rw [head,f.clip_stake f.source f.r.good_fit]
    have g := f.r.good_price.mul_left p.scale_pos.le
    rw [mul_comm _ f.r.src.price,←mul_assoc] at g
    exact ((((valuation f.s).mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : ℝ := Nat.cast (I (r f))
                                            let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have q4 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (good (r f))
                                            have q5 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                              (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q4
                                            have q7 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q2)
                                            have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q13
                                            have q15 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))
                                            have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q14 q15
                                            have q18 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (I (r f))
                                            have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2)
                                              (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q18
                                            have q20 := RankCircuits.Cash.L.negD _ _ 5 q13 (RankCircuits.Cash.L.packD _ _ q19)
                                            have q22 := fun (q12 : q2 < 0) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q12 :); have q21 := (RankCircuits.Cash.L.intersect _ 1 6
                                              (RankCircuits.Cash.L.packD _ _ q17) q20 :); (RankCircuits.Cash.L.botD _ q21 :)
                                            have q23 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps)) 2) => have q11 := (fun (q8 : 0 ≤ q2⁻¹) =>
                                              have q9 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                              (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q8 :);
                                              have q10 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q9) q6 :); (RankCircuits.Cash.L.botD _ q10 :) :); (Or.elim q7 q11 q22 :)
                                            have q24 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (Nat.cast (good (r f))) q2
                                            have q25 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (good (r f)))
                                            have q26 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                            have q27 := RankCircuits.Cash.Proof.preL (Nat.cast (good (r f))) _ _ _ 1 q26
                                            have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                            have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q2⁻¹)) q28
                                            have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (good (r f))) 1 (RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q31 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q24 q29) q30
                                            have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q31 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                            have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (good (r f))) 1 (RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q37 := fun (q1 : ¬0 ≤ Nat.cast (good (r f)) / q2) => have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                              have q35 := (RankCircuits.Cash.L.negD _ _ 1 q34 (RankCircuits.Cash.L.packD _ _ q33) :);
                                              (RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) 5 _ 2
                                                 (RankCircuits.Cash.L.packD _ _ q5) (RankCircuits.Cash.L.refute _ _ q23) q35 rfl :)
                                            exact Classical.byContradiction q37))).trans g).trans
      (valuation f.t).symm).widen (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := (Stage.e p).s
                                       let q3 : ℝ := Nat.cast (Stage.A p)
                                       let q4 := q3 ^ 38
                                       let q5 := q3 ^ 35
                                       let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       let q8 := RankCircuits.Cash.Proof.pre q2 450 RankCircuits.Cash.Proof.eps
                                       let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                       let q10 := q4⁻¹
                                       let q11 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
                                       let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                       let q13 := RankCircuits.Cash.Proof.node q9 q12
                                       let q14 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q13) 1 RankCircuits.Cash.Proof.eps
                                       let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                       let q16 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q8
                                       let q17 := RankCircuits.Cash.Proof.node q16 q12
                                       let q18 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q17) 1 RankCircuits.Cash.Proof.eps
                                       let q19 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                                       let q20 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q15 q19)
                                       have q21 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q22 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.aj ℝ q7 q16 q12)
                                       have q23 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q17
                                       have q24 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q13
                                       have q25 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q9
                                       have q26 := RankCircuits.Cash.Proof.preL q2 _ _ _ 450 (@RankCircuits.Cash.Proof.epsL ℝ q7 q11)
                                       have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
                                       have q28 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
                                       have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q10 _ _ _ 1 1 q28) rfl
                                       let q30 := RankCircuits.Cash.Proof.pre q2 450 q11
                                       let q31 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q30
                                       let q32 := RankCircuits.Cash.Proof.pre q10 2 RankCircuits.Cash.Proof.eps
                                       let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                       have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q27 q29 (@RankCircuits.Cash.Proof.ajs ℝ q7 q31 q33)
                                       have q35 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl
                                       let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q11
                                       have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q28) rfl
                                       have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3))
                                         (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 q28) rfl)) q38
                                       have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q28) rfl
                                       have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q39 q40
                                       have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 8 q28) rfl
                                       have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                                       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 16 1 q28) rfl
                                       have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q44
                                       have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 17 17 q28) rfl
                                       have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q46
                                       have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 34 1 q28) rfl
                                       have q49 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q48
                                       let q50 := q5⁻¹
                                       have q51 := RankCircuits.Cash.Proof.invOther _ _ _ _ q49 q49 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q50)
                                       have q52 := RankCircuits.Cash.L.linkGiven _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                       have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q8) rfl
                                       have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q11) rfl
                                       have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@RankCircuits.Cash.Proof.aj ℝ q7 q16 q12)
                                       let q58 := RankCircuits.Cash.Proof.pre q50 1 RankCircuits.Cash.Proof.eps
                                       let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                                       have q60 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q5)
                                       have q62 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
                                       have q63 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q62
                                       have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q50) q63 (@RankCircuits.Cash.Proof.azr ℝ q7 q59)
                                       let q69 := RankCircuits.Cash.Proof.pre q3 35 RankCircuits.Cash.Proof.eps
                                       have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q71 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
                                       have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q49 q70) q71
                                       let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                                       have q76 := @RankCircuits.Cash.Rules.natNonneg ℝ q7 (Stage.A p)
                                       have q77 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q63
                                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) q76
                                       have q79 := fun (q74 : RankCircuits.Cash.L.D q75 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q48 5 5 _ (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ _ q46))
                                         (RankCircuits.Cash.L.packD _ _ q77) q74 rfl
                                       have q80 := RankCircuits.Cash.L.negD _ _ _ q70 (RankCircuits.Cash.L.refute _ _ q79)
                                       have q82 := fun (q68 : q5 < 0) => have q73 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 q68 :); have q81 := (RankCircuits.Cash.L.intersect _ 1 6
                                         (RankCircuits.Cash.L.packD _ _ q73) q80 :); (RankCircuits.Cash.L.botD _ q81 :)
                                       have q83 := fun (q57 : RankCircuits.Cash.L.D q59 2) => have q67 := (fun (q61 : 0 ≤ q50) => have q65 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q64 q61 :);
                                         have q66 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q65) q57 :); (RankCircuits.Cash.L.botD _ q66 :) :); (Or.elim q60 q67 q82 :)
                                       have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q58) (@Eq.refl Bool true)
                                       let q85 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58
                                       have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q84 (@RankCircuits.Cash.Proof.aj ℝ q7 q16 q85)
                                       have q87 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q16 q85) q12
                                       have q88 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q54 q87
                                       have q89 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl
                                       have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q28) rfl
                                       have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q28) rfl
                                       have q92 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2)) q91
                                       have q93 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q92 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q90
                                       have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q28) rfl
                                       have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q93 q94
                                       have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q28) rfl
                                       have q97 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q96
                                       have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q28) rfl
                                       have q99 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q97 q98
                                       have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 14 q28) rfl
                                       have q101 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q99 q100
                                       have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 28 28 q28) rfl
                                       have q103 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q101 q102
                                       have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 56 56 q28) rfl
                                       have q105 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q103 q104
                                       have q106 := RankCircuits.Cash.Proof.preB q2 _ _ _ 112 112 q28
                                       have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                                       have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q105 q107
                                       have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 224 1 q28) rfl
                                       have q110 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q109
                                       have q111 := RankCircuits.Cash.Proof.preB q2 _ _ _ 225 225 q28
                                       have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
                                       have q113 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q110 q112
                                       have q114 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q113 (@Eq.trans ℝ _ _ q12 (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q4) (@RankCircuits.Cash.Proof.normMul ℝ _ _ q10 _ q12 q12
                                         (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ q11 q11 _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ q7 q11) (@Eq.refl Bool true))))
                                         (@RankCircuits.Cash.Proof.aj ℝ q7 q9 q12)
                                       have q115 := @RankCircuits.Cash.Proof.normAdd ℝ _ (q2 ^ 450 + 1 / q4 :) (q2 ^ 450 :) q13 q9 q17 q114 q113 q22
                                       have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q58) (@Eq.refl Bool true)
                                       have q117 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q50 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q59 q59 (@RankCircuits.Cash.Proof.normOne ℝ q7)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q7 q50) q116
                                       have q118 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 q5) q117
                                       have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q120 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q5) q59 q85 q118 q119
                                       have q121 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q115 q120 (@RankCircuits.Cash.Proof.left0 ℝ _ q16 q12 q85 _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q16 q85) q87)
                                       have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q11) rfl
                                       have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q8) rfl
                                       have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q58) rfl
                                       let q126 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q58
                                       have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@RankCircuits.Cash.Proof.aj ℝ q7 q9 q126)
                                       have q128 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q9 q126) q37
                                       have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q127 q123 q128
                                       have q132 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q133 := @RankCircuits.Cash.Proof.left1 ℝ _ q16 q85 q59 RankCircuits.Cash.Proof.z q16 q132 (@RankCircuits.Cash.Proof.azr ℝ q7 q16)
                                       have q134 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q16 q85) q12 q59 q16 q17 q133 (@RankCircuits.Cash.Proof.aj ℝ q7 q16 q12)
                                       let q135 := RankCircuits.Cash.Proof.pre (Real.log q5⁻¹) 1 RankCircuits.Cash.Proof.eps
                                       have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                       have q138 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.azl ℝ q7 q137)
                                       have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q140 q62
                                       let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q135
                                       let q143 := RankCircuits.Cash.Proof.node q142 q19
                                       have q144 := RankCircuits.Cash.L.negD _ _ _ q141 (@RankCircuits.Cash.L.topD ℝ q7 q143)
                                       have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q28) rfl
                                       have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q28) rfl
                                       have q151 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q150
                                       have q152 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q151 q149
                                       have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 1 q28) rfl
                                       have q154 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q153
                                       have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 19 19 q28) rfl
                                       have q156 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q154 q155
                                       have q157 := RankCircuits.Cash.Proof.invOther _ _ _ _ q156 q156 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q10)
                                       have q158 := RankCircuits.Cash.L.linkGiven _ _ _ q157 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                       have q160 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q4)
                                       have q162 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q10) q63 (@RankCircuits.Cash.Proof.azr ℝ q7 q12)
                                       let q167 := RankCircuits.Cash.Proof.pre q3 38 RankCircuits.Cash.Proof.eps
                                       have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q169 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167)
                                       have q170 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q156 q168) q169
                                       let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 19 RankCircuits.Cash.Proof.eps)
                                       let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 18 RankCircuits.Cash.Proof.eps)
                                       let q178 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 9 RankCircuits.Cash.Proof.eps)
                                       let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 8 RankCircuits.Cash.Proof.eps)
                                       let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                                       let q184 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                                       have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q28) rfl
                                       let q187 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                       let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187
                                       let q189 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                       have q190 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q189
                                       have q191 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q188
                                       have q193 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q28
                                       have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
                                       let q196 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)
                                       have q197 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q28
                                       have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q197 rfl
                                       let q200 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)
                                       have q201 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q28
                                       have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
                                       let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)
                                       have q205 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q28
                                       have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 rfl
                                       let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)
                                       have q209 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q28
                                       have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
                                       let q212 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)
                                       have q213 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q28
                                       have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
                                       let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)
                                       have q217 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q28
                                       have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q217 rfl
                                       let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)
                                       have q221 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q28
                                       have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q221 rfl
                                       let q224 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)
                                       have q225 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q28
                                       have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q225 rfl
                                       let q228 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)
                                       have q229 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q28
                                       have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 rfl
                                       let q232 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)
                                       have q233 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q28
                                       have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q233 rfl
                                       let q236 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)
                                       have q237 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q28
                                       have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q237 rfl
                                       let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)
                                       have q241 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q28
                                       have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 rfl
                                       let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps)
                                       have q245 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q244
                                       let q247 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                       let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q247
                                       have q249 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q248
                                       have q250 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q251 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨16, 0, 0⟩) rfl
                                       have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q28 rfl
                                       have q253 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                       have q254 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl
                                       have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q28 rfl
                                       have q256 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                       have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q28 rfl
                                       have q258 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q259 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q250 q250 q35 q35 q257 q258
                                       have q260 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q259 q259 q254 q254 q255 q256
                                       have q261 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q260 q250 q251 q35 q252 q253
                                       have q262 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨32, 0, 0⟩) rfl
                                       have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q28 rfl
                                       have q264 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                       have q265 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q261 q261 q262 q262 q263 q264
                                       have q266 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1024, 0, 0⟩) rfl
                                       have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q28 rfl
                                       have q268 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                       have q269 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q265 q265 q266 q266 q267 q268
                                       have q270 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1048576, 0, 0⟩) rfl
                                       have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q28 rfl
                                       have q272 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                       have q273 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q269 q269 q270 q270 q271 q272
                                       have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                       have q275 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q248 (RankCircuits.Cash.Proof.leaf
                                         ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q248 q274 (@RankCircuits.Cash.Proof.azl ℝ q7 q248)
                                       have q276 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1099511627776, 0, 0⟩) rfl
                                       have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q28 rfl
                                       have q278 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl
                                       have q279 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q276 q277 (RankCircuits.Cash.L.packD _ _ q278)
                                       have q280 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1099511627775⟩) rfl
                                       have q281 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast p.n)
                                       have q282 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2)
                                       have q283 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q282 q257
                                       have q284 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q283 q255
                                       have q285 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q252
                                       have q286 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q285 q263
                                       have q287 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q286 q267
                                       have q288 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q287 q271
                                       have q289 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                       have q290 := @RankCircuits.Cash.Proof.ajs ℝ q7 q248 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q291 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q281 (RankCircuits.Cash.Proof.normNeg _ _ _ q288 q289) q290
                                       have q292 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q291 (Stage.lower p)
                                       have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q247 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q274 q293 q62
                                       have q295 := RankCircuits.Cash.L.negD _ _ 5 q294 (RankCircuits.Cash.L.packD _ _ q292)
                                       have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q28 rfl
                                       have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q247) rfl
                                       have q298 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q296 q297 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q299 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q280 q298 q295
                                       have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q247 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                       have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q301 q62
                                       have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q28 rfl
                                       have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q247) rfl
                                       have q305 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q248
                                       have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q303 q304 q305
                                       have q307 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q276 q306 (RankCircuits.Cash.L.negD _ _ _ q302 q299)
                                       have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                       let q309 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q248) 1 RankCircuits.Cash.Proof.eps
                                       let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q309
                                       have q311 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q308 (@RankCircuits.Cash.Proof.azr ℝ q7 q310)
                                       let q312 := RankCircuits.Cash.Proof.node q310 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q314 := fun (q246 : RankCircuits.Cash.L.D q248 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q249 q273 q275 q311 _ _ _ _ q246 q279 q307 (@RankCircuits.Cash.L.topD ℝ q7 q312)
                                         (@Eq.refl Bool true)
                                       have q315 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Stage.N p)
                                       have q316 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q317 := @RankCircuits.Cash.Proof.aj ℝ q7 q248 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps))
                                       have q318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q281 (RankCircuits.Cash.Proof.normNeg _ _ _ q315 q316) q317
                                       have q319 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q318 (Stage.cast_N p)
                                       have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q321 := @RankCircuits.Cash.Proof.left1 ℝ _ q248 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                         (Stage.N p) 1 RankCircuits.Cash.Proof.eps)) q244 RankCircuits.Cash.Proof.z q248 q320 (@RankCircuits.Cash.Proof.azr ℝ q7 q248)
                                       let q322 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q244) 1 RankCircuits.Cash.Proof.eps
                                       have q323 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q322 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q324 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q323 (@RankCircuits.Cash.Proof.azr ℝ q7 q310)
                                       let q325 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q322
                                       let q326 := RankCircuits.Cash.Proof.node q310 q325
                                       have q328 := fun (q243 : RankCircuits.Cash.L.D q244 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q249 q245 q321 q324 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q314) q243
                                         (RankCircuits.Cash.L.packD _ _ q319) (@RankCircuits.Cash.L.topD ℝ q7 q326) (@Eq.refl Bool true)
                                       have q330 := fun (q239 : RankCircuits.Cash.L.D q240 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q242 _ _ _ (RankCircuits.Cash.L.refute _ _ q328) (RankCircuits.Cash.L.refute _ _ q328) q239 rfl
                                       have q332 := fun (q235 : RankCircuits.Cash.L.D q236 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q238 _ _ _ (RankCircuits.Cash.L.refute _ _ q330) (RankCircuits.Cash.L.refute _ _ q328) q235 rfl
                                       have q334 := fun (q231 : RankCircuits.Cash.L.D q232 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q234 _ _ _ (RankCircuits.Cash.L.refute _ _ q332) (RankCircuits.Cash.L.refute _ _ q332) q231 rfl
                                       have q336 := fun (q227 : RankCircuits.Cash.L.D q228 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q230 _ _ _ (RankCircuits.Cash.L.refute _ _ q334) (RankCircuits.Cash.L.refute _ _ q328) q227 rfl
                                       have q338 := fun (q223 : RankCircuits.Cash.L.D q224 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q226 _ _ _ (RankCircuits.Cash.L.refute _ _ q336) (RankCircuits.Cash.L.refute _ _ q336) q223 rfl
                                       have q340 := fun (q219 : RankCircuits.Cash.L.D q220 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q222 _ _ _ (RankCircuits.Cash.L.refute _ _ q338) (RankCircuits.Cash.L.refute _ _ q328) q219 rfl
                                       have q342 := fun (q215 : RankCircuits.Cash.L.D q216 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q218 _ _ _ (RankCircuits.Cash.L.refute _ _ q340) (RankCircuits.Cash.L.refute _ _ q340) q215 rfl
                                       have q344 := fun (q211 : RankCircuits.Cash.L.D q212 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q214 _ _ _ (RankCircuits.Cash.L.refute _ _ q342) (RankCircuits.Cash.L.refute _ _ q328) q211 rfl
                                       have q346 := fun (q207 : RankCircuits.Cash.L.D q208 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q210 _ _ _ (RankCircuits.Cash.L.refute _ _ q344) (RankCircuits.Cash.L.refute _ _ q344) q207 rfl
                                       have q348 := fun (q203 : RankCircuits.Cash.L.D q204 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q206 _ _ _ (RankCircuits.Cash.L.refute _ _ q346) (RankCircuits.Cash.L.refute _ _ q346) q203 rfl
                                       have q350 := fun (q199 : RankCircuits.Cash.L.D q200 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q202 _ _ _ (RankCircuits.Cash.L.refute _ _ q348) (RankCircuits.Cash.L.refute _ _ q328) q199 rfl
                                       have q352 := fun (q195 : RankCircuits.Cash.L.D q196 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q198 _ _ _ (RankCircuits.Cash.L.refute _ _ q350) (RankCircuits.Cash.L.refute _ _ q350) q195 rfl
                                       have q354 := fun (q192 : RankCircuits.Cash.L.D q189 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q194 _ _ _ (RankCircuits.Cash.L.refute _ _ q352) (RankCircuits.Cash.L.refute _ _ q352) q192 rfl
                                       have q355 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q315) q242
                                       have q356 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q355 q315 q238
                                       have q357 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q356 q234
                                       have q358 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q357 q315 q230
                                       have q359 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q358 q226
                                       have q360 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q359 q315 q222
                                       have q361 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q360 q218
                                       have q362 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q361 q315 q214
                                       have q363 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q362 q210
                                       have q364 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q363 q206
                                       have q365 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q364 q315 q202
                                       have q366 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q365 q198
                                       have q367 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q366 q194
                                       have q368 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q369 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q368
                                       have q370 := @RankCircuits.Cash.Proof.aj ℝ q7 q189 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187)
                                       have q371 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q367 q369 q370
                                       have q372 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q371 (Stage.cast_A p)
                                       have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q374 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q373 (@RankCircuits.Cash.Proof.azr ℝ q7 q189)
                                       let q375 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q188) 1 RankCircuits.Cash.Proof.eps
                                       have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q375 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q377 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q189) 1 RankCircuits.Cash.Proof.eps
                                       let q378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q377
                                       have q379 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q376 (@RankCircuits.Cash.Proof.azr ℝ q7 q378)
                                       let q380 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q375
                                       let q381 := RankCircuits.Cash.Proof.node q378 q380
                                       have q383 := fun (q186 : RankCircuits.Cash.L.D q188 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q190 q191 q374 q379 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q354) q186
                                         (RankCircuits.Cash.L.packD _ _ q372) (@RankCircuits.Cash.L.topD ℝ q7 q381) (@Eq.refl Bool true)
                                       have q385 := fun (q183 : RankCircuits.Cash.L.D q184 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q185 _ _ _ (RankCircuits.Cash.L.refute _ _ q383) (RankCircuits.Cash.L.refute _ _ q383) q183 rfl
                                       have q387 := fun (q181 : RankCircuits.Cash.L.D q182 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q385) (RankCircuits.Cash.L.refute _ _ q385) q181 rfl
                                       have q389 := fun (q179 : RankCircuits.Cash.L.D q180 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ _ _ (RankCircuits.Cash.L.refute _ _ q387) (RankCircuits.Cash.L.refute _ _ q387) q179 rfl
                                       have q391 := fun (q177 : RankCircuits.Cash.L.D q178 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q150 _ _ _ (RankCircuits.Cash.L.refute _ _ q389) (RankCircuits.Cash.L.refute _ _ q383) q177 rfl
                                       have q393 := fun (q175 : RankCircuits.Cash.L.D q176 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q149 _ _ _ (RankCircuits.Cash.L.refute _ _ q391) (RankCircuits.Cash.L.refute _ _ q391) q175 rfl
                                       have q395 := fun (q173 : RankCircuits.Cash.L.D q174 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q153 _ _ _ (RankCircuits.Cash.L.refute _ _ q393) (RankCircuits.Cash.L.refute _ _ q383) q173 rfl
                                       have q397 := fun (q172 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q155 _ _ _ (RankCircuits.Cash.L.refute _ _ q395)
                                         (RankCircuits.Cash.L.refute _ _ q395) q172 rfl
                                       have q398 := RankCircuits.Cash.L.negD _ _ _ q168 (RankCircuits.Cash.L.refute _ _ q397)
                                       have q400 := fun (q166 : q4 ≤ 0) => have q171 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q170 q166 :); have q399 := (RankCircuits.Cash.L.intersect _ 5 2
                                         (RankCircuits.Cash.L.packD _ _ q171) q398 :); (RankCircuits.Cash.L.botD _ q399 :)
                                       have q401 := fun (q159 : RankCircuits.Cash.L.D q12 6) => have q165 := (fun (q161 : 0 < q10) => have q163 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q162 q161 :);
                                         have q164 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q163) q159 :); (RankCircuits.Cash.L.botD _ q164 :) :); (Or.elim (And.left (And.right q160)) q165 q400 :)
                                       have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 225 RankCircuits.Cash.Proof.eps)
                                       let q407 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 224 RankCircuits.Cash.Proof.eps)
                                       let q409 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 112 RankCircuits.Cash.Proof.eps)
                                       let q411 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 56 RankCircuits.Cash.Proof.eps)
                                       let q413 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 28 RankCircuits.Cash.Proof.eps)
                                       let q415 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
                                       let q417 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
                                       let q419 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                                       let q421 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                                       let q423 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                       have q424 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q62) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                                       have q426 := fun (q422 : RankCircuits.Cash.L.D q423 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q91 1 1 _ (RankCircuits.Cash.L.packD _ _ q424) (RankCircuits.Cash.L.packD _ _ q424) q422 rfl
                                       have q428 := fun (q420 : RankCircuits.Cash.L.D q421 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q90 _ 1 _ (RankCircuits.Cash.L.refute _ _ q426) (RankCircuits.Cash.L.packD _ _ q424) q420 rfl
                                       have q430 := fun (q418 : RankCircuits.Cash.L.D q419 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q94 _ _ _ (RankCircuits.Cash.L.refute _ _ q428) (RankCircuits.Cash.L.refute _ _ q428) q418 rfl
                                       have q432 := fun (q416 : RankCircuits.Cash.L.D q417 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q96 _ 1 _ (RankCircuits.Cash.L.refute _ _ q430) (RankCircuits.Cash.L.packD _ _ q424) q416 rfl
                                       have q434 := fun (q414 : RankCircuits.Cash.L.D q415 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q98 _ _ _ (RankCircuits.Cash.L.refute _ _ q432) (RankCircuits.Cash.L.refute _ _ q432) q414 rfl
                                       have q436 := fun (q412 : RankCircuits.Cash.L.D q413 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q100 _ _ _ (RankCircuits.Cash.L.refute _ _ q434) (RankCircuits.Cash.L.refute _ _ q434) q412 rfl
                                       have q438 := fun (q410 : RankCircuits.Cash.L.D q411 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _ (RankCircuits.Cash.L.refute _ _ q436) (RankCircuits.Cash.L.refute _ _ q436) q410 rfl
                                       have q440 := fun (q408 : RankCircuits.Cash.L.D q409 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q104 _ _ _ (RankCircuits.Cash.L.refute _ _ q438) (RankCircuits.Cash.L.refute _ _ q438) q408 rfl
                                       have q442 := fun (q406 : RankCircuits.Cash.L.D q407 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q107 _ _ _ (RankCircuits.Cash.L.refute _ _ q440) (RankCircuits.Cash.L.refute _ _ q440) q406 rfl
                                       have q444 := fun (q404 : RankCircuits.Cash.L.D q405 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q109 _ 1 _ (RankCircuits.Cash.L.refute _ _ q442) (RankCircuits.Cash.L.packD _ _ q424) q404 rfl
                                       have q446 := fun (q403 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q112 _ _ _ (RankCircuits.Cash.L.refute _ _ q444) (RankCircuits.Cash.L.refute _ _ q444) q403 rfl
                                       have q447 := RankCircuits.Cash.L.negD _ _ _ q402 (RankCircuits.Cash.L.refute _ _ q446)
                                       have q448 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q402 (@RankCircuits.Cash.Proof.azl ℝ q7 q12)
                                       have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q450 := RankCircuits.Cash.Proof.pre (Real.log q4⁻¹) 1 RankCircuits.Cash.Proof.eps
                                       let q451 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q450
                                       have q452 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q449 (@RankCircuits.Cash.Proof.azl ℝ q7 q451)
                                       have q453 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q450 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q454 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q453 q62
                                       have q455 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.azl ℝ q7 q15)
                                       let q456 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps
                                       let q457 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q456
                                       have q458 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.azl ℝ q7 q457)
                                       have q459 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q8 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q460 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q459 (@RankCircuits.Cash.Proof.aj ℝ q7 q9 q12)
                                       have q461 := RankCircuits.Cash.Proof.preR q2 _ _ _ 450 (@RankCircuits.Cash.Proof.epsR ℝ q7 q11)
                                       have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q461 rfl
                                       have q463 := @RankCircuits.Cash.Proof.mulR ℝ _ q16 q12 q12 q31 q33 (RankCircuits.Cash.Proof.node q33 q31) q462 q29 (@RankCircuits.Cash.Proof.ajs ℝ q7 q31 q33)
                                       let q464 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q450
                                       let q465 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q464
                                       have q466 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q465 q15)
                                       have q467 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q465 q457)
                                       have q469 := fun (q148 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q33 q31) 2) => RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ q448 q158 q24
                                         (RankCircuits.Cash.L.linkNeg _ _ _ q25 q402) q452 q455 q458 q460 q463 _ _ 2 _ _ _ (RankCircuits.Cash.L.refute _ _ q401) (@RankCircuits.Cash.L.topD ℝ q7 q13) q447 q466 q467 q148 (@Eq.refl Bool true)
                                       have q470 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q449 (@RankCircuits.Cash.Proof.azl ℝ q7 q137)
                                       have q471 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.azr ℝ q7 q15)
                                       have q472 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q471 (@RankCircuits.Cash.Proof.azl ℝ q7 q15)
                                       have q473 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q140 (@RankCircuits.Cash.Proof.azr ℝ q7 q457)
                                       have q474 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q473 (@RankCircuits.Cash.Proof.azl ℝ q7 q457)
                                       have q475 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q457 q19))
                                       have q479 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                       have q480 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q481 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                       have q482 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q480 q481
                                       have q483 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q250 q482)
                                       have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q28 rfl
                                       have q485 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                       have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q485 rfl
                                       have q487 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q484 q486 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q488 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q479 q487 q483
                                       have q489 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q488
                                       have q490 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨7206448727506363, 0, 2499⟩) rfl
                                       have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7206448727506363, 0, 2499⟩) (⟨7206448727506363, 0, 2499⟩) q28 rfl
                                       have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨7206448727506363, 0, 2499⟩) (⟨0, 4158683080000, 0⟩) q485 rfl
                                       have q493 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q491 q492 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q494 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q489 q490 q493
                                       let q496 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q236) 1 RankCircuits.Cash.Proof.eps
                                       let q497 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q496
                                       let q498 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q240) 1 RankCircuits.Cash.Proof.eps
                                       let q499 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q497 q325) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q498)
                                       have q500 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q240
                                       have q501 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q236
                                       let q502 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q498
                                       let q503 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q322
                                       have q504 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q323 (@RankCircuits.Cash.Proof.azr ℝ q7 q497)
                                       have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q498 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q506 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q504 q505 (@RankCircuits.Cash.Proof.azr ℝ q7 q497)
                                       have q507 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q500 q245 q501 q238 (@RankCircuits.Cash.Proof.ajs ℝ q7 q502 q503) q506
                                       have q508 := @RankCircuits.Cash.L.weaken ℝ _ q236 1 3 rfl (RankCircuits.Cash.L.refute _ _ q332)
                                       have q510 := fun (q495 : RankCircuits.Cash.L.D q499 3) => RankCircuits.Cash.L.orClash _ _ _ _ q507 q508 q495
                                       have q511 := @RankCircuits.Cash.L.unpackD ℝ q7 q499 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q510)
                                       have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨384, 0, 0⟩) (⟨0, 384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q498) rfl
                                       have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨384, 0, 0⟩) (⟨384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q496) (@Eq.refl Bool true)
                                       have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨384, 0, 0⟩) (⟨0, 384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       let q515 := RankCircuits.Cash.Proof.leaf ⟨384, 0, 0⟩ q496
                                       let q516 := RankCircuits.Cash.Proof.leaf ⟨0, 384, 0⟩ q322
                                       have q517 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q513 q514 (@RankCircuits.Cash.Proof.aj ℝ q7 q515 q516)
                                       let q518 := RankCircuits.Cash.Proof.leaf ⟨0, 384, 0⟩ q498
                                       have q519 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q515 q516) q518
                                       have q520 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q517 q512 q519
                                       have q521 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q494 (RankCircuits.Cash.Proof.heqMul _ _ _ q511 q520) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q518 _ _ _
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ q515 q516 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q515) (@RankCircuits.Cash.Proof.aj ℝ _ _ q516) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q518))
                                       have q524 := fun (q522 : RankCircuits.Cash.L.D q312 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q249 q273 q275 q311 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q7 q248) q279 q307 q522 rfl
                                       have q525 := @RankCircuits.Cash.L.unpackD ℝ q7 q312 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q524)
                                       have q526 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1500, 0, 0⟩) rfl
                                       have q527 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1500, 0, 0⟩) (⟨1500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q309) (@Eq.refl Bool true)
                                       have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 40, 0⟩) (⟨1500, 0, 0⟩) (⟨0, 60000, 0⟩) q485 rfl
                                       let q529 := RankCircuits.Cash.Proof.leaf ⟨1500, 0, 0⟩ q309
                                       have q530 := @RankCircuits.Cash.Proof.aj ℝ q7 q529 (RankCircuits.Cash.Proof.leaf ⟨0, 60000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q527 q528 q530
                                       have q532 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q525 q526 q531
                                       let q533 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨7206448727506363, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q515
                                       have q534 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 4158683080000, 0⟩) (⟨0, 60000, 0⟩) (⟨0, 4158683140000, 0⟩) rfl
                                       have q535 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 4158683140000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q516
                                       have q536 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q534 q535
                                       let q537 := RankCircuits.Cash.Proof.node q533 q529
                                       let q538 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4158683140000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q516
                                       have q539 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q533 q529) q536 (@RankCircuits.Cash.Proof.aj ℝ q7 q537 q538)
                                       have q540 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q537 q538) q518
                                       have q541 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q539 q540
                                       have q542 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q521 q532 q541
                                       let q544 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q200) 1 RankCircuits.Cash.Proof.eps
                                       let q545 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q544
                                       let q546 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q204) 1 RankCircuits.Cash.Proof.eps
                                       let q547 := RankCircuits.Cash.Proof.node q545 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q546) q325)
                                       have q548 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q204
                                       have q549 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q200
                                       let q550 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q546
                                       have q551 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q546 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q552 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q546) q325 q550 q503 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q551 q323 q62
                                       have q553 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q552 (@RankCircuits.Cash.Proof.azr ℝ q7 q545)
                                       have q554 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q548 q245 q549 q202 (@RankCircuits.Cash.Proof.aj ℝ q7 q550 q503) q553
                                       have q555 := @RankCircuits.Cash.L.weaken ℝ _ q200 1 3 rfl (RankCircuits.Cash.L.refute _ _ q350)
                                       have q557 := fun (q543 : RankCircuits.Cash.L.D q547 3) => RankCircuits.Cash.L.orClash _ _ _ _ q554 q555 q543
                                       have q558 := @RankCircuits.Cash.L.unpackD ℝ q7 q547 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q557)
                                       have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q544) (@Eq.refl Bool true)
                                       have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q546) (@Eq.refl Bool true)
                                       have q561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       let q562 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q546
                                       let q563 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q322
                                       have q564 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q560 q561 (@RankCircuits.Cash.Proof.aj ℝ q7 q562 q563)
                                       let q565 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q544
                                       have q566 := @RankCircuits.Cash.Proof.aj ℝ q7 q565 (RankCircuits.Cash.Proof.node q562 q563)
                                       have q567 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q559 q564 q566
                                       have q568 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨0, 384, 0⟩) (⟨0, 12, 0⟩) (⟨0, 396, 0⟩) rfl
                                       have q569 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 4158683140000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q562
                                       let q570 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4158683140000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q562
                                       let q571 := RankCircuits.Cash.Proof.leaf ⟨0, 396, 0⟩ q322
                                       have q572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q569 q568 (@RankCircuits.Cash.Proof.aj ℝ q7 q570 q571)
                                       let q573 := RankCircuits.Cash.Proof.node q537 q565
                                       let q574 := RankCircuits.Cash.Proof.node q570 q571
                                       have q575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q537 q565) q572 (@RankCircuits.Cash.Proof.aj ℝ q7 q573 q574)
                                       have q576 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q573 q574) q518
                                       have q577 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q575 q576
                                       have q578 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q542 (RankCircuits.Cash.Proof.heqMul _ _ _ q558 q567) q577
                                       let q580 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q178) 1 RankCircuits.Cash.Proof.eps
                                       let q581 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q580
                                       let q582 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q180) 1 RankCircuits.Cash.Proof.eps
                                       let q583 := RankCircuits.Cash.Proof.node q581 (RankCircuits.Cash.Proof.node q380 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q582))
                                       have q584 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q180
                                       have q585 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q178
                                       let q586 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q582
                                       let q587 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q375
                                       have q588 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q582 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q589 := @RankCircuits.Cash.Proof.both ℝ _ q380 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q582) q587 q586 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q376 q588 q62
                                       have q590 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q589 (@RankCircuits.Cash.Proof.azr ℝ q7 q581)
                                       have q591 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q584 q191 q585 q150 (@RankCircuits.Cash.Proof.ajs ℝ q7 q586 q587) q590
                                       have q592 := @RankCircuits.Cash.L.weaken ℝ _ q178 1 3 rfl (RankCircuits.Cash.L.refute _ _ q391)
                                       have q594 := fun (q579 : RankCircuits.Cash.L.D q583 3) => RankCircuits.Cash.L.orClash _ _ _ _ q591 q592 q579
                                       have q595 := @RankCircuits.Cash.L.unpackD ℝ q7 q583 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q594)
                                       have q596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q580) (@Eq.refl Bool true)
                                       have q597 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q598 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q582) (@Eq.refl Bool true)
                                       let q599 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q375
                                       let q600 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q582
                                       have q601 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q597 q598 (@RankCircuits.Cash.Proof.aj ℝ q7 q599 q600)
                                       let q602 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q580
                                       have q603 := @RankCircuits.Cash.Proof.aj ℝ q7 q602 (RankCircuits.Cash.Proof.node q599 q600)
                                       have q604 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q596 q601 q603
                                       have q605 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                       have q606 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                       have q607 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q608 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q606 q607
                                       have q609 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q250 q608)
                                       have q610 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q611 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q606 q610 q62
                                       have q612 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q28 rfl
                                       have q613 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q485 rfl
                                       have q614 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q612 q613 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q615 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q605 q614 (RankCircuits.Cash.L.negD _ _ 1 q611 q609)
                                       have q616 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                       have q617 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q616 q62
                                       have q618 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                         (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                         (RankCircuits.Cash.L.negD _ _ _ q617 q615)
                                       have q619 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨7206448727511363, 0, 2499⟩) rfl
                                       have q620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7206448727511363, 0, 2499⟩) (⟨0, 7206448727511363, 2499⟩) q28 rfl
                                       have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨7206448727511363, 0, 2499⟩) (⟨4158683140000, 0, 0⟩) q485 rfl
                                       have q622 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q620 q621 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q623 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q618 q619 q622
                                       have q624 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q595 q604) q623 (@RankCircuits.Cash.Proof.left0 ℝ _ q602 _ _ _ _
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q602 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q602 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q625 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q208
                                       let q626 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q208) 1 RankCircuits.Cash.Proof.eps
                                       have q627 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q626 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q628 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q626 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q629 := @RankCircuits.Cash.Proof.left1 ℝ _ q550 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q626) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q626) RankCircuits.Cash.Proof.z q550 q628
                                         (@RankCircuits.Cash.Proof.azr ℝ q7 q550)
                                       have q630 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q625 q548 q206 q627 q629
                                       have q631 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q630)
                                       have q632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q546) rfl
                                       have q633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨12, 0, 0⟩) (⟨0, 24, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q626) (@Eq.refl Bool true)
                                       let q634 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q546
                                       have q635 := @RankCircuits.Cash.Proof.aj ℝ q7 q634 (RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q626)
                                       have q636 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q632 q633 q635
                                       have q637 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q212
                                       let q638 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q212) 1 RankCircuits.Cash.Proof.eps
                                       have q639 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q638 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q640 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q638 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q641 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q626)
                                       have q642 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q640 q641
                                       have q643 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q637 q625 q210 q639 q642
                                       have q644 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q643)
                                       have q645 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨24, 0, 0⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q626) rfl
                                       have q646 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨24, 0, 0⟩) (⟨0, 48, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q638) (@Eq.refl Bool true)
                                       let q647 := RankCircuits.Cash.Proof.leaf ⟨0, 48, 0⟩ q638
                                       have q648 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q626) q647
                                       have q649 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q645 q646 q648
                                       have q650 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q631 q636) (RankCircuits.Cash.Proof.heqMul _ _ _ q644 q649)
                                         (@RankCircuits.Cash.Proof.right0 ℝ _ _ q647 _ q634 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q634 _ _ _ q634 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q626 _ _ (@Eq.refl Bool true))
                                         (@RankCircuits.Cash.Proof.azr ℝ _ q634)) (@RankCircuits.Cash.Proof.aj ℝ _ q634 q647))
                                       have q651 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q624 q650 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q634 q647 _ _ _
                                         (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q634 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q634) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q599 q600 q647 _ _
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q600 q647) (@RankCircuits.Cash.Proof.aj ℝ _ q599 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q654 := fun (q652 : RankCircuits.Cash.L.D q326 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q249 q245 q321 q324 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q7 q248)
                                         (@RankCircuits.Cash.L.topD ℝ q7 q244) (RankCircuits.Cash.L.packD _ _ q319) q652 rfl
                                       have q655 := @RankCircuits.Cash.L.unpackD ℝ q7 q326 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q654)
                                       have q656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1500, 0⟩) (⟨0, 1500, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q309) rfl
                                       have q657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1500, 0⟩) (⟨1500, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       let q658 := RankCircuits.Cash.Proof.leaf ⟨0, 1500, 0⟩ q309
                                       have q659 := @RankCircuits.Cash.Proof.aj ℝ q7 q658 (RankCircuits.Cash.Proof.leaf ⟨1500, 0, 0⟩ q322)
                                       have q660 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q656 q657 q659
                                       have q661 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q196
                                       let q662 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q196) 1 RankCircuits.Cash.Proof.eps
                                       have q663 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q662 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q664 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q662 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q665 := @RankCircuits.Cash.Proof.left1 ℝ _ q378 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q662) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q662) RankCircuits.Cash.Proof.z q378 q664
                                         (@RankCircuits.Cash.Proof.azr ℝ q7 q378)
                                       have q666 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q661 q190 q194 q663 q665
                                       have q667 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q666)
                                       have q668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q377) (@Eq.refl Bool true)
                                       have q669 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨0, 6, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q662) (@Eq.refl Bool true)
                                       let q670 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q377
                                       let q671 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ q662
                                       have q672 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q668 q669 (@RankCircuits.Cash.Proof.aj ℝ q7 q670 q671)
                                       let q674 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 17 RankCircuits.Cash.Proof.eps)
                                       let q675 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q674) 1 RankCircuits.Cash.Proof.eps
                                       let q676 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q675
                                       let q677 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 16 RankCircuits.Cash.Proof.eps)
                                       let q678 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q677) 1 RankCircuits.Cash.Proof.eps
                                       let q679 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q676 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q678)) q380
                                       have q680 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q677
                                       have q681 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q674
                                       let q682 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q678
                                       have q683 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q678 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q684 := @RankCircuits.Cash.Proof.left1 ℝ _ q676 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q678) q682 RankCircuits.Cash.Proof.z q676 q683 (@RankCircuits.Cash.Proof.azr ℝ q7 q676)
                                       have q685 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q684 q376 (@RankCircuits.Cash.Proof.azr ℝ q7 q676)
                                       have q686 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q680 q191 q681 q44 (@RankCircuits.Cash.Proof.aj ℝ q7 q682 q587) q685
                                       have q690 := fun (q688 : RankCircuits.Cash.L.D q677 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q389) (RankCircuits.Cash.L.refute _ _ q389) q688 rfl
                                       have q692 := fun (q687 : RankCircuits.Cash.L.D q674 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q44 _ _ _ (RankCircuits.Cash.L.refute _ _ q690) (RankCircuits.Cash.L.refute _ _ q383) q687 rfl
                                       have q693 := @RankCircuits.Cash.L.weaken ℝ _ q674 1 3 rfl (RankCircuits.Cash.L.refute _ _ q692)
                                       have q695 := fun (q673 : RankCircuits.Cash.L.D q679 3) => RankCircuits.Cash.L.orClash _ _ _ _ q686 q693 q673
                                       have q696 := @RankCircuits.Cash.L.unpackD ℝ q7 q679 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q695)
                                       have q697 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q698 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q675) (@Eq.refl Bool true)
                                       have q699 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q678) (@Eq.refl Bool true)
                                       let q700 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q675
                                       let q701 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q678
                                       have q702 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q698 q699 (@RankCircuits.Cash.Proof.aj ℝ q7 q700 q701)
                                       let q703 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q375
                                       have q704 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q700 q701) q703
                                       have q705 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q702 q697 q704
                                       let q706 := RankCircuits.Cash.Proof.node q670 q700
                                       have q707 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q670 q700) (@RankCircuits.Cash.Proof.aj ℝ q7 q706 q701)
                                       let q708 := RankCircuits.Cash.Proof.node q706 q701
                                       have q709 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q707 (@RankCircuits.Cash.Proof.aj ℝ q7 q708 q703)
                                       have q710 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q708 q703) q671
                                       have q711 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q709 q710
                                       have q712 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q667 q672) (RankCircuits.Cash.Proof.heqMul _ _ _ q696 q705) q711
                                       have q713 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q582 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q714 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q582 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q715 := @RankCircuits.Cash.Proof.left1 ℝ _ q682 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q582) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q582) RankCircuits.Cash.Proof.z q682 q714
                                         (@RankCircuits.Cash.Proof.azr ℝ q7 q682)
                                       have q716 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q584 q680 q42 q713 q715
                                       have q717 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q716)
                                       have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q678) rfl
                                       have q719 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q582) rfl
                                       let q720 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q582
                                       have q721 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q678) q720
                                       have q722 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q718 q719 q721
                                       have q723 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q678 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have q724 := @RankCircuits.Cash.Proof.left1 ℝ _ q706 q701 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q678) RankCircuits.Cash.Proof.z q706 q723 (@RankCircuits.Cash.Proof.azr ℝ q7 q706)
                                       let q725 := RankCircuits.Cash.Proof.node q703 q720
                                       have q726 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q724 (@RankCircuits.Cash.Proof.aj ℝ q7 q703 q720) (@RankCircuits.Cash.Proof.aj ℝ q7 q706 q725)
                                       have q727 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q706 q725) q671
                                       have q728 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q726 q727
                                       have q729 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q712 (RankCircuits.Cash.Proof.heqMul _ _ _ q717 q722) q728
                                       let q731 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q228) 1 RankCircuits.Cash.Proof.eps
                                       let q732 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q232) 1 RankCircuits.Cash.Proof.eps
                                       let q733 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q732
                                       let q734 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q503 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q731)) q733
                                       have q735 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q232
                                       have q736 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q228
                                       have q737 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q732 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q738 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q731
                                       have q739 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q323 (@RankCircuits.Cash.Proof.azl ℝ q7 q738)
                                       have q740 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q739 q737 (@RankCircuits.Cash.Proof.azr ℝ q7 q738)
                                       have q741 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q735 q245 q736 q230 (@RankCircuits.Cash.Proof.ajs ℝ q7 q733 q503) q740
                                       have q742 := @RankCircuits.Cash.L.weaken ℝ _ q228 1 3 rfl (RankCircuits.Cash.L.refute _ _ q336)
                                       have q743 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q732 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q744 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q745 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q731 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q746 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q744 q745 q62
                                       have q747 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q746 q743 q62
                                       have q749 := fun (q730 : RankCircuits.Cash.L.D q734 3) => RankCircuits.Cash.L.orClash _ _ _ _ q741 q742 (RankCircuits.Cash.L.negD _ _ _ q747 q730)
                                       have q750 := @RankCircuits.Cash.L.unpackD ℝ q7 q734 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q749)
                                       have q751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 192, 0⟩) (⟨0, 192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q732) rfl
                                       have q752 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 192, 0⟩) (⟨0, 192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q753 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 192, 0⟩) (⟨192, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q731) rfl
                                       have q754 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q752 q753 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q755 := RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ q322
                                       let q756 := RankCircuits.Cash.Proof.leaf ⟨192, 0, 0⟩ q731
                                       let q757 := RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ q732
                                       have q758 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q755 q756) q757
                                       have q759 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q754 q751 q758
                                       let q760 := RankCircuits.Cash.Proof.node q706 q756
                                       have q761 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q706 q756) (@RankCircuits.Cash.Proof.aj ℝ q7 q755 q760)
                                       let q762 := RankCircuits.Cash.Proof.node q755 q760
                                       have q763 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q761 (@RankCircuits.Cash.Proof.aj ℝ q7 q762 q725)
                                       let q764 := RankCircuits.Cash.Proof.node q671 q757
                                       have q765 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q762 q725) q764
                                       have q766 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q763 (@RankCircuits.Cash.Proof.aj ℝ q7 q671 q757) q765
                                       have q767 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q729 (RankCircuits.Cash.Proof.heqMul _ _ _ q750 q759) q766
                                       have q768 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨1500, 0, 0⟩) (⟨0, 192, 0⟩) (⟨1308, 0, 0⟩) rfl
                                       let q769 := RankCircuits.Cash.Proof.leaf ⟨1308, 0, 0⟩ q322
                                       have q770 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q768 (@RankCircuits.Cash.Proof.aj ℝ q7 q769 q760)
                                       let q771 := RankCircuits.Cash.Proof.node q769 q760
                                       have q772 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q770 (@RankCircuits.Cash.Proof.aj ℝ q7 q658 q771)
                                       let q773 := RankCircuits.Cash.Proof.node q658 q771
                                       have q774 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q772 (@RankCircuits.Cash.Proof.aj ℝ q7 q773 q725)
                                       have q775 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q773 q725) q764
                                       have q776 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q774 q775
                                       have q777 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q655 q660) q767 q776
                                       have q778 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 7206448727511363, 2499⟩ RankCircuits.Cash.Proof.eps) q658
                                       let q779 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q602 (RankCircuits.Cash.Proof.leaf ⟨4158683140000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q634
                                       let q780 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 7206448727511363, 2499⟩ RankCircuits.Cash.Proof.eps) q658
                                       let q781 := RankCircuits.Cash.Proof.node q779 q771
                                       have q782 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q778 (@RankCircuits.Cash.Proof.aj ℝ q7 q779 q771) (@RankCircuits.Cash.Proof.aj ℝ q7 q780 q781)
                                       have q783 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q375 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have q784 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q582 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                       have q785 := @RankCircuits.Cash.Proof.left1 ℝ _ q647 q600 q720 RankCircuits.Cash.Proof.z q647 q784 (@RankCircuits.Cash.Proof.azr ℝ q7 q647)
                                       let q786 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q375
                                       have q787 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q783 q785 (@RankCircuits.Cash.Proof.aj ℝ q7 q786 q647)
                                       let q788 := RankCircuits.Cash.Proof.node q780 q781
                                       let q789 := RankCircuits.Cash.Proof.node q786 q647
                                       have q790 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q782 q787 (@RankCircuits.Cash.Proof.aj ℝ q7 q788 q789)
                                       have q791 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q788 q789) q764
                                       have q792 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q790 q791
                                       have q793 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q651 q777 q792
                                       have q794 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q309 (⟨1500, 0, 0⟩) (⟨0, 1500, 0⟩) rfl
                                       have q795 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨7206448727506363, 0, 2499⟩) (⟨0, 7206448727511363, 2499⟩) (⟨0, 2, 0⟩) rfl
                                       have q796 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q515
                                       let q797 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q515
                                       have q798 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨7206448727506363, 0, 2499⟩ RankCircuits.Cash.Proof.eps) q515 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 7206448727511363, 2499⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q797 q795 q796
                                       have q799 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q798 q794 (@RankCircuits.Cash.Proof.azr ℝ q7 q797)
                                       have q800 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q799 (@RankCircuits.Cash.Proof.aj ℝ q7 q797 q565)
                                       have q801 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q546 (⟨0, 12, 0⟩) (⟨12, 0, 0⟩) rfl
                                       have q802 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 4158683140000, 0⟩) (⟨4158683140000, 0, 0⟩) rfl
                                       have q803 := @RankCircuits.Cash.Proof.right1 ℝ _ q602 (RankCircuits.Cash.Proof.leaf ⟨4158683140000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4158683140000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q602 q802 (@RankCircuits.Cash.Proof.azr ℝ q7 q602)
                                       have q804 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q803 q801 (@RankCircuits.Cash.Proof.azr ℝ q7 q602)
                                       have q805 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨0, 396, 0⟩) (⟨1308, 0, 0⟩) (⟨912, 0, 0⟩) rfl
                                       let q806 := RankCircuits.Cash.Proof.leaf ⟨912, 0, 0⟩ q322
                                       have q807 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q805 (@RankCircuits.Cash.Proof.aj ℝ q7 q806 q760)
                                       let q808 := RankCircuits.Cash.Proof.node q806 q760
                                       have q809 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q804 q807 (@RankCircuits.Cash.Proof.aj ℝ q7 q602 q808)
                                       have q810 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q800 q809 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q811 := RankCircuits.Cash.Proof.node q797 q565
                                       let q812 := RankCircuits.Cash.Proof.node q811 (RankCircuits.Cash.Proof.node q602 q808)
                                       let q813 := RankCircuits.Cash.Proof.node q518 q789
                                       have q814 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q810 (@RankCircuits.Cash.Proof.aj ℝ q7 q518 q789) (@RankCircuits.Cash.Proof.aj ℝ q7 q812 q813)
                                       have q815 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q812 q813) q764
                                       have q816 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q814 q815
                                       have q817 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q578 q793 q816
                                       have q818 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q4))
                                       have q819 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q4)
                                       let q820 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
                                       have q821 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q820 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q822 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q450 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q823 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q822
                                       let q824 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q820
                                       have q825 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q819 q821) q823 (@RankCircuits.Cash.Proof.ajs ℝ q7 q824 q464)
                                       have q826 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q825 q818
                                       have q827 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q820 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q828 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q820
                                       have q829 := @RankCircuits.Cash.Proof.both ℝ _ q464 q824 q451 q828 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q453 q827 q62
                                       have q830 := RankCircuits.Cash.L.negD _ _ 4 q829 (RankCircuits.Cash.L.packD _ _ q826)
                                       have q831 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q451 q828) RankCircuits.Cash.Proof.Kind.eq q830
                                       have q832 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q450) rfl
                                       have q833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q820) (@Eq.refl Bool true)
                                       have q834 := @RankCircuits.Cash.Proof.mulL ℝ _ q451 q828 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q464 q824 (RankCircuits.Cash.Proof.node q464 q824) q832 q833
                                         (@RankCircuits.Cash.Proof.aj ℝ q7 q464 q824)
                                       have q835 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q220
                                       have q836 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q216
                                       let q837 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q220) 1 RankCircuits.Cash.Proof.eps
                                       have q838 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q837 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q839 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q837 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q840 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q216) 1 RankCircuits.Cash.Proof.eps
                                       let q841 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q840
                                       have q842 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q839 (@RankCircuits.Cash.Proof.azr ℝ q7 q841)
                                       have q843 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q835 q836 q218 q838 q842
                                       have q844 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q843)
                                       have q845 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨48, 0, 0⟩) (⟨48, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q840) (@Eq.refl Bool true)
                                       have q846 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨48, 0, 0⟩) (⟨0, 96, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q837) (@Eq.refl Bool true)
                                       let q847 := RankCircuits.Cash.Proof.leaf ⟨48, 0, 0⟩ q840
                                       let q848 := RankCircuits.Cash.Proof.leaf ⟨0, 96, 0⟩ q837
                                       have q849 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q845 q846 (@RankCircuits.Cash.Proof.aj ℝ q7 q847 q848)
                                       have q850 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q5))
                                       have q851 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q5)
                                       let q852 := RankCircuits.Cash.Proof.pre (Real.log q5) 1 RankCircuits.Cash.Proof.eps
                                       have q853 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q852 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q854 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q139
                                       let q855 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q852
                                       let q856 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q135
                                       have q857 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q851 q853) q854 (@RankCircuits.Cash.Proof.ajs ℝ q7 q855 q856)
                                       have q858 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q857 q850
                                       have q859 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q852 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q860 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q859 q62
                                       have q861 := RankCircuits.Cash.L.negD _ _ 4 q860 (RankCircuits.Cash.L.packD _ _ q858)
                                       let q862 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q852
                                       have q863 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q142 q862) RankCircuits.Cash.Proof.Kind.eq q861
                                       have q864 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q675 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q865 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 34 RankCircuits.Cash.Proof.eps)
                                       have q866 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q865
                                       have q867 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q675 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q868 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q865) 1 RankCircuits.Cash.Proof.eps
                                       let q869 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q868
                                       have q870 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q867 (@RankCircuits.Cash.Proof.azl ℝ q7 q869)
                                       have q871 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q681 q866 q46 q864 q870
                                       have q872 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q868 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q873 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q867 q872 q62
                                       have q874 := RankCircuits.Cash.L.negD _ _ 4 q873 (RankCircuits.Cash.L.packD _ _ q871)
                                       have q875 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q675) rfl
                                       have q876 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q868) rfl
                                       let q877 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q868
                                       have q878 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q875 q876 (@RankCircuits.Cash.Proof.aj ℝ q7 q676 q877)
                                       have q879 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q878 q874
                                       have q880 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q676 q877) RankCircuits.Cash.Proof.Kind.eq q879
                                       have q881 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q675) rfl
                                       have q882 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q868) rfl
                                       let q883 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q675
                                       let q884 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q868
                                       have q885 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q881 q882 (@RankCircuits.Cash.Proof.aj ℝ q7 q883 q884)
                                       have q886 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q863 (RankCircuits.Cash.Proof.heqMul _ _ _ q880 q885) (@RankCircuits.Cash.Proof.left0 ℝ _ q142 q862 _ _ _
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q883 q884 q142 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q142 q884) (@RankCircuits.Cash.Proof.aj ℝ _ q883 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q862))
                                       have q887 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q888 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q322 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q889 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q322) q502 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q322) RankCircuits.Cash.Proof.z q502 q888
                                         (@RankCircuits.Cash.Proof.azl ℝ q7 q502)
                                       have q890 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q245 q500 q242 q887 q889
                                       have q891 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q498 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q892 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q888 q891 q62
                                       have q893 := RankCircuits.Cash.L.negD _ _ 4 q892 (RankCircuits.Cash.L.packD _ _ q890)
                                       have q894 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q498) rfl
                                       have q896 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q894 q895 (@RankCircuits.Cash.Proof.aj ℝ _ q503 _)
                                       have q897 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q896 q893
                                       have q898 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q503 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q498)) RankCircuits.Cash.Proof.Kind.eq q897
                                       have q899 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 768, 0⟩) (⟨0, 768, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q900 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 768, 0⟩) (⟨384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q498) rfl
                                       have q901 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q899 q900 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q902 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q886 (RankCircuits.Cash.Proof.heqMul _ _ _ q898 q901) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q862 _ _ _
                                         (@RankCircuits.Cash.Proof.both ℝ _ q883 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q883 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q862))
                                       let q903 := RankCircuits.Cash.Proof.node q142 q884
                                       let q904 := RankCircuits.Cash.Proof.node q903 (RankCircuits.Cash.Proof.leaf ⟨384, 0, 0⟩ q498)
                                       let q905 := RankCircuits.Cash.Proof.node q847 q904
                                       have q906 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q847 q904) (@RankCircuits.Cash.Proof.aj ℝ q7 q905 q848)
                                       let q907 := RankCircuits.Cash.Proof.leaf ⟨0, 768, 0⟩ q322
                                       let q908 := RankCircuits.Cash.Proof.node q907 q883
                                       let q909 := RankCircuits.Cash.Proof.node q905 q848
                                       have q910 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q906 (@RankCircuits.Cash.Proof.aj ℝ q7 q908 q909)
                                       have q911 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q908 q909) q862
                                       have q912 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q910 q911
                                       have q913 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q844 q849) q902 q912
                                       let q914 := RankCircuits.Cash.Proof.node q464 q905
                                       have q915 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q464 q905) (@RankCircuits.Cash.Proof.aj ℝ q7 q914 q848)
                                       let q916 := RankCircuits.Cash.Proof.node q914 q848
                                       have q917 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q915 (@RankCircuits.Cash.Proof.aj ℝ q7 q908 q916)
                                       let q918 := RankCircuits.Cash.Proof.node q824 q862
                                       have q919 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q908 q916) q918
                                       have q920 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q917 (@RankCircuits.Cash.Proof.aj ℝ q7 q824 q862) q919
                                       have q921 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q831 q834) q913 q920
                                       have q922 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q224
                                       have q923 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q731 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q924 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q731 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q925 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q224) 1 RankCircuits.Cash.Proof.eps
                                       let q926 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q925
                                       have q927 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q924 (@RankCircuits.Cash.Proof.azl ℝ q7 q926)
                                       have q928 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q736 q922 q226 q923 q927
                                       have q929 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q925 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q930 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q924 q929 q62
                                       have q931 := RankCircuits.Cash.L.negD _ _ 4 q930 (RankCircuits.Cash.L.packD _ _ q928)
                                       have q932 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q731) rfl
                                       have q933 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q925) rfl
                                       have q934 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q932 q933 (@RankCircuits.Cash.Proof.aj ℝ _ q738 _)
                                       have q935 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q934 q931
                                       have q936 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q738 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q925)) RankCircuits.Cash.Proof.Kind.eq q935
                                       have q937 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 192, 0⟩) (⟨0, 192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q731) rfl
                                       have q938 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 192, 0⟩) (⟨96, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q925) rfl
                                       have q939 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q937 q938 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q940 := RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ q731
                                       let q941 := RankCircuits.Cash.Proof.node q883 q940
                                       have q942 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q883 q940) (@RankCircuits.Cash.Proof.aj ℝ q7 q907 q941)
                                       let q943 := RankCircuits.Cash.Proof.leaf ⟨96, 0, 0⟩ q925
                                       let q944 := RankCircuits.Cash.Proof.node q914 q943
                                       have q945 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q914 q943) (@RankCircuits.Cash.Proof.aj ℝ q7 q944 q848)
                                       let q946 := RankCircuits.Cash.Proof.node q907 q941
                                       let q947 := RankCircuits.Cash.Proof.node q944 q848
                                       have q948 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q942 q945 (@RankCircuits.Cash.Proof.aj ℝ q7 q946 q947)
                                       have q949 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q946 q947) q918
                                       have q950 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q948 q949
                                       have q951 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q921 (RankCircuits.Cash.Proof.heqMul _ _ _ q936 q939) q950
                                       have q954 := fun (q952 : RankCircuits.Cash.L.D q381 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q190 q191 q374 q379 _ _ 4 _ (@RankCircuits.Cash.L.topD ℝ q7 q189)
                                         (@RankCircuits.Cash.L.topD ℝ q7 q188) (RankCircuits.Cash.L.packD _ _ q372) q952 rfl
                                       have q955 := @RankCircuits.Cash.L.unpackD ℝ q7 q381 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q954)
                                       have q956 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q377) rfl
                                       have q957 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       let q958 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q377
                                       let q959 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q375
                                       have q960 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q956 q957 (@RankCircuits.Cash.Proof.aj ℝ q7 q958 q959)
                                       let q962 := RankCircuits.Cash.Proof.node q503 (RankCircuits.Cash.Proof.node q926 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q837))
                                       have q963 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q925 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q964 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q837)
                                       have q965 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q963 q964
                                       have q966 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q323 q965 q964
                                       have q967 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q922 q245 q835 q222 (@RankCircuits.Cash.Proof.ajs ℝ q7 q926 q503) q966
                                       have q968 := @RankCircuits.Cash.L.weaken ℝ _ q220 1 3 rfl (RankCircuits.Cash.L.refute _ _ q340)
                                       have q969 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q837 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q970 := @RankCircuits.Cash.Proof.both ℝ _ q926 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q837) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q925) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ q837) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q929 q969 q62
                                       have q971 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q744 q970 q62
                                       have q973 := fun (q961 : RankCircuits.Cash.L.D q962 3) => RankCircuits.Cash.L.orClash _ _ _ _ q967 q968 (RankCircuits.Cash.L.negD _ _ _ q971 q961)
                                       have q974 := @RankCircuits.Cash.L.unpackD ℝ q7 q962 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q973)
                                       have q975 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 96, 0⟩) (⟨0, 96, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q976 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 96, 0⟩) (⟨0, 96, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q925) rfl
                                       have q977 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 96, 0⟩) (⟨96, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q837) rfl
                                       let q978 := RankCircuits.Cash.Proof.leaf ⟨0, 96, 0⟩ q925
                                       let q979 := RankCircuits.Cash.Proof.leaf ⟨96, 0, 0⟩ q837
                                       have q980 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q976 q977 (@RankCircuits.Cash.Proof.aj ℝ q7 q978 q979)
                                       have q981 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 96, 0⟩ q322) (RankCircuits.Cash.Proof.node q978 q979)
                                       have q982 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q975 q980 q981
                                       have q983 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q955 q960) (RankCircuits.Cash.Proof.heqMul _ _ _ q974 q982)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q958 q959 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q958 _) (@RankCircuits.Cash.Proof.right1 ℝ _ q978 q979 q959 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q959 q979)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q978 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q985 := RankCircuits.Cash.Proof.node q503 (RankCircuits.Cash.Proof.node q841 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q638))
                                       have q986 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q840 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q987 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q638)
                                       have q988 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q986 q987
                                       have q989 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q323 q988 q987
                                       have q990 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q836 q245 q637 q214 (@RankCircuits.Cash.Proof.ajs ℝ q7 q841 q503) q989
                                       have q991 := @RankCircuits.Cash.L.weaken ℝ _ q212 1 3 rfl (RankCircuits.Cash.L.refute _ _ q344)
                                       have q992 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q840 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q993 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q638 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q994 := @RankCircuits.Cash.Proof.both ℝ _ q841 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q638) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q840) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ q638) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q992 q993 q62
                                       have q995 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q744 q994 q62
                                       have q997 := fun (q984 : RankCircuits.Cash.L.D q985 3) => RankCircuits.Cash.L.orClash _ _ _ _ q990 q991 (RankCircuits.Cash.L.negD _ _ _ q995 q984)
                                       have q998 := @RankCircuits.Cash.L.unpackD ℝ q7 q985 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q997)
                                       have q999 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 48, 0⟩) (⟨0, 48, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q1000 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 48, 0⟩) (⟨0, 48, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q840) rfl
                                       have q1001 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 48, 0⟩) (⟨48, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q638) rfl
                                       let q1002 := RankCircuits.Cash.Proof.leaf ⟨0, 48, 0⟩ q840
                                       let q1003 := RankCircuits.Cash.Proof.leaf ⟨48, 0, 0⟩ q638
                                       have q1004 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1000 q1001 (@RankCircuits.Cash.Proof.aj ℝ q7 q1002 q1003)
                                       have q1005 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 48, 0⟩ q322) (RankCircuits.Cash.Proof.node q1002 q1003)
                                       have q1006 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q999 q1004 q1005
                                       have q1007 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨0, 96, 0⟩) (⟨0, 48, 0⟩) (⟨0, 144, 0⟩) rfl
                                       let q1008 := RankCircuits.Cash.Proof.leaf ⟨0, 144, 0⟩ q322
                                       have q1009 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1007 (@RankCircuits.Cash.Proof.aj ℝ q7 q1008 q958)
                                       let q1010 := RankCircuits.Cash.Proof.node q959 q979
                                       let q1011 := RankCircuits.Cash.Proof.node q1002 q978
                                       let q1012 := RankCircuits.Cash.Proof.node q1010 q1003
                                       have q1013 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q978 q1002) (@RankCircuits.Cash.Proof.aj ℝ q7 q1010 q1003) (@RankCircuits.Cash.Proof.aj ℝ q7 q1011 q1012)
                                       have q1014 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1008 q958) (RankCircuits.Cash.Proof.node q1011 q1012)
                                       have q1015 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1009 q1013 q1014
                                       have q1016 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q983 (RankCircuits.Cash.Proof.heqMul _ _ _ q998 q1006) q1015
                                       have q1017 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q925 (⟨96, 0, 0⟩) (⟨0, 96, 0⟩) rfl
                                       have q1018 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q840 (⟨48, 0, 0⟩) (⟨0, 48, 0⟩) rfl
                                       have q1019 := @RankCircuits.Cash.Proof.left0 ℝ _ q847 q904 q1002 RankCircuits.Cash.Proof.z q904 q1018 (@RankCircuits.Cash.Proof.azl ℝ q7 q904)
                                       let q1020 := RankCircuits.Cash.Proof.node q464 q904
                                       have q1021 := @RankCircuits.Cash.Proof.left1 ℝ _ q464 q905 q1002 q904 q1020 q1019 (@RankCircuits.Cash.Proof.aj ℝ q7 q464 q904)
                                       have q1022 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1021 q1017 (@RankCircuits.Cash.Proof.azr ℝ q7 q1020)
                                       have q1023 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q837 (⟨0, 96, 0⟩) (⟨96, 0, 0⟩) rfl
                                       have q1024 := @RankCircuits.Cash.Proof.right1 ℝ _ q959 q979 q848 RankCircuits.Cash.Proof.z q959 q1023 (@RankCircuits.Cash.Proof.azr ℝ q7 q959)
                                       let q1025 := RankCircuits.Cash.Proof.node q959 q1003
                                       have q1026 := @RankCircuits.Cash.Proof.right0 ℝ _ q1010 q1003 q848 q959 q1025 q1024 (@RankCircuits.Cash.Proof.aj ℝ q7 q959 q1003)
                                       have q1027 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1022 q1026 (@RankCircuits.Cash.Proof.aj ℝ q7 q1020 q1025)
                                       have q1028 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨0, 768, 0⟩) (⟨0, 144, 0⟩) (⟨0, 912, 0⟩) rfl
                                       let q1029 := RankCircuits.Cash.Proof.node q958 q883
                                       have q1030 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q883 q958) (@RankCircuits.Cash.Proof.aj ℝ q7 q1029 q940)
                                       let q1031 := RankCircuits.Cash.Proof.leaf ⟨0, 912, 0⟩ q322
                                       let q1032 := RankCircuits.Cash.Proof.node q1029 q940
                                       have q1033 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1028 q1030 (@RankCircuits.Cash.Proof.aj ℝ q7 q1031 q1032)
                                       let q1034 := RankCircuits.Cash.Proof.node q1031 q1032
                                       let q1035 := RankCircuits.Cash.Proof.node q1020 q1025
                                       have q1036 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1033 q1027 (@RankCircuits.Cash.Proof.aj ℝ q7 q1034 q1035)
                                       have q1037 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1034 q1035) q918
                                       have q1038 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1036 q1037
                                       have q1039 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q951 q1016 q1038
                                       have q1040 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q322 (⟨912, 0, 0⟩) (⟨0, 912, 0⟩) rfl
                                       have q1041 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q377 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                       have q1042 := @RankCircuits.Cash.Proof.both ℝ _ q670 q700 q958 q883 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1041 q867 q62
                                       have q1043 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q731 (⟨192, 0, 0⟩) (⟨0, 192, 0⟩) rfl
                                       have q1044 := @RankCircuits.Cash.Proof.both ℝ _ q706 q756 q1029 q940 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1042 q1043 q62
                                       have q1045 := @RankCircuits.Cash.Proof.both ℝ _ q806 q760 q1031 q1032 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1040 q1044 q62
                                       have q1046 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1045 (@RankCircuits.Cash.Proof.azr ℝ q7 q602)
                                       have q1047 := @RankCircuits.Cash.Proof.left1 ℝ _ q811 (RankCircuits.Cash.Proof.node q602 q808) q1034 q602 (RankCircuits.Cash.Proof.node q811 q602) q1046 (@RankCircuits.Cash.Proof.aj ℝ q7 q811 q602)
                                       have q1048 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q375 (⟨0, 2, 0⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1049 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q638 (⟨0, 48, 0⟩) (⟨48, 0, 0⟩) rfl
                                       have q1050 := @RankCircuits.Cash.Proof.both ℝ _ q786 q647 q959 q1003 q587 RankCircuits.Cash.Proof.z q587 q1048 q1049 (@RankCircuits.Cash.Proof.azr ℝ q7 q587)
                                       have q1051 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q498 (⟨0, 384, 0⟩) (⟨384, 0, 0⟩) rfl
                                       have q1052 := @RankCircuits.Cash.Proof.right1 ℝ _ q903 (RankCircuits.Cash.Proof.leaf ⟨384, 0, 0⟩ q498) q518 RankCircuits.Cash.Proof.z q903 q1051 (@RankCircuits.Cash.Proof.azr ℝ q7 q903)
                                       have q1053 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1052 (@RankCircuits.Cash.Proof.aj ℝ q7 q464 q903)
                                       let q1054 := RankCircuits.Cash.Proof.node q464 q903
                                       have q1055 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1053 q1050 (@RankCircuits.Cash.Proof.aj ℝ q7 q1054 q587)
                                       have q1056 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1047 q1055 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1057 := RankCircuits.Cash.Proof.node q824 q671
                                       let q1058 := RankCircuits.Cash.Proof.node q862 q757
                                       have q1059 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q671 q824) (@RankCircuits.Cash.Proof.ajs ℝ q7 q757 q862) (@RankCircuits.Cash.Proof.aj ℝ q7 q1057 q1058)
                                       have q1060 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q811 q602) (RankCircuits.Cash.Proof.node q1054 q587))
                                         (RankCircuits.Cash.Proof.node q1057 q1058)
                                       have q1061 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1056 q1059 q1060
                                       have q1062 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q817 q1039 q1061
                                       have q1063 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q174
                                       let q1064 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q174) 1 RankCircuits.Cash.Proof.eps
                                       have q1065 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1064 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1066 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1064 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1067 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1064
                                       have q1068 := @RankCircuits.Cash.Proof.left1 ℝ _ q828 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1064) q1067 RankCircuits.Cash.Proof.z q828 q1066 (@RankCircuits.Cash.Proof.azr ℝ q7 q828)
                                       have q1069 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1063 (RankCircuits.Cash.L.linkGiven _ _ _ q156 q819) q155 q1065 q1068
                                       have q1070 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1069)
                                       let q1072 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                       let q1073 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q451) q1072
                                       have q1074 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q449 (@RankCircuits.Cash.Proof.azl ℝ q7 q15)
                                       have q1075 := RankCircuits.Cash.Proof.preB q2 _ _ _ 450 450 q28
                                       have q1076 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1075 rfl
                                       have q1077 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                       let q1078 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 900 RankCircuits.Cash.Proof.eps)
                                       have q1079 := @RankCircuits.Cash.Proof.aj ℝ q7 q1078 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                                       have q1080 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1076 q1077 q1079
                                       have q1081 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q461 rfl
                                       have q1082 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q10 _ _ _ 1 1 q28) rfl
                                       let q1083 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
                                       have q1084 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30) q1083
                                       have q1085 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q1081 q1082 q1084
                                       have q1086 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q1087 := RankCircuits.Cash.Proof.node q1078 q1083
                                       have q1088 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1078 q1083) q1086 (@RankCircuits.Cash.Proof.azr ℝ q7 q1087)
                                       have q1089 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1080 q1085 q1088
                                       have q1091 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q453 (@RankCircuits.Cash.Proof.azl ℝ q7 q457)
                                       have q1092 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1094 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q4)
                                       have q1101 := RankCircuits.Cash.L.negD _ _ 5 q168 (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ q174 _ q155))
                                       have q1103 := fun (q1099 : q4 < 0) => have q1100 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q170 q1099 :); have q1102 := (RankCircuits.Cash.L.intersect _ 1 6
                                         (RankCircuits.Cash.L.packD _ _ q1100) q1101 :); (RankCircuits.Cash.L.botD _ q1102 :)
                                       have q1104 := fun (q1093 : RankCircuits.Cash.L.D q12 2) => have q1098 := (fun (q1095 : 0 ≤ q10) => have q1096 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q162 q1095 :);
                                         have q1097 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q1096) q1093 :); (RankCircuits.Cash.L.botD _ q1097 :) :); (Or.elim q1094 q1098 q1103 :)
                                       have q1105 := RankCircuits.Cash.L.negD _ _ _ q1092 (RankCircuits.Cash.L.refute _ _ q1104)
                                       have q1106 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1092 (@RankCircuits.Cash.Proof.azr ℝ q7 q9)
                                       have q1107 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q456 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q1108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q456
                                       have q1109 := @RankCircuits.Cash.Proof.both ℝ _ q451 q1108 q464 q457 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q822 q1107 q62
                                       have q1110 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.node q451 q1108)
                                       have q1112 := fun (q1090 : RankCircuits.Cash.L.D q13 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 (RankCircuits.Cash.L.linkNeg _ _ _ q158 q1092) q1106 q1091 _ 6 _ 7
                                         (RankCircuits.Cash.L.refute _ _ q446) q1105 q1090 (RankCircuits.Cash.L.negD _ _ _ q1109 q1110) (@Eq.refl Bool true)
                                       let q1114 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q1072 q457)
                                       have q1115 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q822 q1115 q62
                                       have q1118 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q453 (@RankCircuits.Cash.Proof.azl ℝ q7 q15)
                                       have q1120 := fun (q1117 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q451 q1072) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q24 q158
                                         (@RankCircuits.Cash.Proof.aj ℝ q7 q9 q12) q1118 _ _ _ 6 (@RankCircuits.Cash.L.topD ℝ q7 q13) (RankCircuits.Cash.L.refute _ _ q401) (RankCircuits.Cash.L.refute _ _ q446)
                                         (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q1116 q1117) rfl
                                       have q1121 := RankCircuits.Cash.L.negD _ _ _ q1116 (RankCircuits.Cash.L.refute _ _ q1120)
                                       have q1122 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q464 q15) RankCircuits.Cash.Proof.Kind.gt q1121
                                       have q1123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨57599999995136, 0, 0⟩) (⟨0, 57599999995136, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q498) rfl
                                       have q1124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨57599999995136, 0, 0⟩) (⟨57599999995136, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q496) rfl
                                       have q1125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨57599999995136, 0, 0⟩) (⟨0, 57599999995136, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       let q1126 := RankCircuits.Cash.Proof.leaf ⟨57599999995136, 0, 0⟩ q496
                                       let q1127 := RankCircuits.Cash.Proof.leaf ⟨0, 57599999995136, 0⟩ q322
                                       have q1128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1124 q1125 (@RankCircuits.Cash.Proof.aj ℝ q7 q1126 q1127)
                                       let q1129 := RankCircuits.Cash.Proof.leaf ⟨0, 57599999995136, 0⟩ q498
                                       have q1130 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1126 q1127) q1129
                                       have q1131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1128 q1123 q1130
                                       have q1132 := RankCircuits.Cash.Proof.preB q3 _ _ _ 156 156 q28
                                       have q1133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1132 rfl
                                       let q1134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 156 RankCircuits.Cash.Proof.eps)
                                       have q1135 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1134
                                       let q1136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 312 RankCircuits.Cash.Proof.eps)
                                       have q1137 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1136
                                       let q1138 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1134) 1 RankCircuits.Cash.Proof.eps
                                       have q1139 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1138 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1140 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1138 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1141 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1136) 1 RankCircuits.Cash.Proof.eps
                                       let q1142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1141
                                       have q1143 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1140 (@RankCircuits.Cash.Proof.azr ℝ q7 q1142)
                                       have q1144 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1135 q1137 q1133 q1139 q1143
                                       have q1145 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1144)
                                       have q1146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1440000000, 0, 0⟩) (⟨1440000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1141) (@Eq.refl Bool true)
                                       have q1147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1440000000, 0, 0⟩) (⟨0, 2880000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1138) (@Eq.refl Bool true)
                                       let q1148 := RankCircuits.Cash.Proof.leaf ⟨1440000000, 0, 0⟩ q1141
                                       let q1149 := RankCircuits.Cash.Proof.leaf ⟨0, 2880000000, 0⟩ q1138
                                       have q1150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1146 q1147 (@RankCircuits.Cash.Proof.aj ℝ q7 q1148 q1149)
                                       let q1151 := RankCircuits.Cash.Proof.node q1126 q1148
                                       have q1152 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1126 q1148) (@RankCircuits.Cash.Proof.aj ℝ q7 q1151 q1127)
                                       let q1153 := RankCircuits.Cash.Proof.node q1151 q1127
                                       have q1154 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1152 (@RankCircuits.Cash.Proof.aj ℝ q7 q1153 q1129)
                                       have q1155 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1153 q1129) q1149
                                       have q1156 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1154 q1155
                                       have q1157 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q511 q1131) (RankCircuits.Cash.Proof.heqMul _ _ _ q1145 q1150) q1156
                                       have q1158 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨540509647536959101449625951, 0, 1249⟩ RankCircuits.Cash.Proof.eps) q1151
                                       have q1159 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 623832461947320714320000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1127
                                       let q1160 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨540509647536959101449625951, 0, 1249⟩ RankCircuits.Cash.Proof.eps) q1151
                                       let q1161 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 623832461947320714320000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1127
                                       have q1162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1158 q1159 (@RankCircuits.Cash.Proof.aj ℝ q7 q1160 q1161)
                                       let q1163 := RankCircuits.Cash.Proof.node q1160 q1161
                                       have q1164 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1162 (@RankCircuits.Cash.Proof.aj ℝ q7 q1163 q1129)
                                       have q1165 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1163 q1129) q1149
                                       have q1166 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1164 q1165
                                       have q1167 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨540509647536959101449625951, 0, 1249⟩) rfl
                                       have q1168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨540509647536959101449625951, 0, 1249⟩) (⟨540509647536959101449625951, 0, 1249⟩) q28 rfl
                                       have q1169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨540509647536959101449625951, 0, 1249⟩) (⟨0, 623832461947320714320000, 0⟩) q485 rfl
                                       have q1170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1168 q1169 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q1171 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q489 q1167 q1170
                                       have q1172 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1171 q1157 q1166
                                       let q1173 := RankCircuits.Cash.Proof.leaf ⟨224999999981000, 0, 0⟩ q309
                                       have q1174 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 623832461947320714320000, 0⟩) (⟨0, 8999999999240000, 0⟩) (⟨0, 623832470947320713560000, 0⟩) rfl
                                       have q1175 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 623832470947320713560000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1127
                                       have q1176 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1174 q1175
                                       let q1177 := RankCircuits.Cash.Proof.node q1160 q1173
                                       let q1178 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 623832470947320713560000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1127
                                       have q1179 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1160 q1173) q1176 (@RankCircuits.Cash.Proof.aj ℝ q7 q1177 q1178)
                                       let q1180 := RankCircuits.Cash.Proof.node q1177 q1178
                                       have q1181 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1179 (@RankCircuits.Cash.Proof.aj ℝ q7 q1180 q1129)
                                       have q1182 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1180 q1129) q1149
                                       have q1183 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1181 q1182
                                       have q1184 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨224999999981000, 0, 0⟩) rfl
                                       have q1185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨224999999981000, 0, 0⟩) (⟨224999999981000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q309) rfl
                                       have q1186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 40, 0⟩) (⟨224999999981000, 0, 0⟩) (⟨0, 8999999999240000, 0⟩) q485 rfl
                                       have q1187 := @RankCircuits.Cash.Proof.aj ℝ q7 q1173 (RankCircuits.Cash.Proof.leaf ⟨0, 8999999999240000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q1188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1185 q1186 q1187
                                       have q1189 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q525 q1184 q1188
                                       have q1190 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1172 q1189 q1183
                                       let q1191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 48 RankCircuits.Cash.Proof.eps)
                                       have q1192 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1191
                                       let q1193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 96 RankCircuits.Cash.Proof.eps)
                                       have q1194 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1193
                                       have q1195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 48 48 q28) rfl
                                       let q1196 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1191) 1 RankCircuits.Cash.Proof.eps
                                       have q1197 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1196 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1198 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1196 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1199 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1193) 1 RankCircuits.Cash.Proof.eps
                                       let q1200 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1199
                                       have q1201 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1198 (@RankCircuits.Cash.Proof.azr ℝ q7 q1200)
                                       have q1202 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1192 q1194 q1195 q1197 q1201
                                       have q1203 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1202)
                                       have q1204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨460800, 0, 0⟩) (⟨460800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1199) (@Eq.refl Bool true)
                                       have q1205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨460800, 0, 0⟩) (⟨0, 921600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1196) (@Eq.refl Bool true)
                                       let q1206 := RankCircuits.Cash.Proof.leaf ⟨460800, 0, 0⟩ q1199
                                       let q1207 := RankCircuits.Cash.Proof.leaf ⟨0, 921600, 0⟩ q1196
                                       have q1208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1204 q1205 (@RankCircuits.Cash.Proof.aj ℝ q7 q1206 q1207)
                                       let q1209 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6250 RankCircuits.Cash.Proof.eps)
                                       have q1210 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1209
                                       let q1211 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12500 RankCircuits.Cash.Proof.eps)
                                       have q1212 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1211
                                       have q1213 := RankCircuits.Cash.Proof.preB p.L _ _ _ 6250 6250 q28
                                       have q1214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1213 rfl
                                       let q1215 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1209) 1 RankCircuits.Cash.Proof.eps
                                       have q1216 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1215 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1217 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1215 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1218 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1211) 1 RankCircuits.Cash.Proof.eps
                                       let q1219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1218
                                       have q1220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1217 (@RankCircuits.Cash.Proof.azr ℝ q7 q1219)
                                       have q1221 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1210 q1212 q1214 q1216 q1220
                                       have q1222 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1221)
                                       have q1223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3600, 0, 0⟩) (⟨3600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1218) (@Eq.refl Bool true)
                                       have q1224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3600, 0, 0⟩) (⟨0, 7200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1215) (@Eq.refl Bool true)
                                       let q1225 := RankCircuits.Cash.Proof.leaf ⟨3600, 0, 0⟩ q1218
                                       let q1226 := RankCircuits.Cash.Proof.leaf ⟨0, 7200, 0⟩ q1215
                                       have q1227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1223 q1224 (@RankCircuits.Cash.Proof.aj ℝ q7 q1225 q1226)
                                       have q1228 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1203 q1208) (RankCircuits.Cash.Proof.heqMul _ _ _ q1222 q1227)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q1206 q1207 q1225 q1226 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1206 q1225) (@RankCircuits.Cash.Proof.aj ℝ _ q1207 q1226) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q1229 := RankCircuits.Cash.Proof.node q1206 q1225
                                       let q1230 := RankCircuits.Cash.Proof.node q1177 q1229
                                       have q1231 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1177 q1229) (@RankCircuits.Cash.Proof.aj ℝ q7 q1230 q1178)
                                       let q1232 := RankCircuits.Cash.Proof.node q1230 q1178
                                       have q1233 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1231 (@RankCircuits.Cash.Proof.aj ℝ q7 q1232 q1129)
                                       let q1234 := RankCircuits.Cash.Proof.node q1207 q1226
                                       let q1235 := RankCircuits.Cash.Proof.node q1234 q1149
                                       have q1236 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1232 q1129) q1235
                                       have q1237 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1233 (@RankCircuits.Cash.Proof.ajs ℝ q7 q1149 q1234) q1236
                                       have q1238 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1190 q1228 q1237
                                       have q1239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1799999999848, 0, 0⟩) (⟨1799999999848, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q544) rfl
                                       have q1240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1799999999848, 0, 0⟩) (⟨0, 1799999999848, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q546) rfl
                                       have q1241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1799999999848, 0, 0⟩) (⟨0, 1799999999848, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       let q1242 := RankCircuits.Cash.Proof.leaf ⟨0, 1799999999848, 0⟩ q546
                                       let q1243 := RankCircuits.Cash.Proof.leaf ⟨0, 1799999999848, 0⟩ q322
                                       have q1244 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1240 q1241 (@RankCircuits.Cash.Proof.aj ℝ q7 q1242 q1243)
                                       let q1245 := RankCircuits.Cash.Proof.leaf ⟨1799999999848, 0, 0⟩ q544
                                       have q1246 := @RankCircuits.Cash.Proof.aj ℝ q7 q1245 (RankCircuits.Cash.Proof.node q1242 q1243)
                                       have q1247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1239 q1244 q1246
                                       have q1248 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨0, 57599999995136, 0⟩) (⟨0, 1799999999848, 0⟩) (⟨0, 59399999994984, 0⟩) rfl
                                       have q1249 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 623832470947320713560000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1242
                                       let q1250 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 623832470947320713560000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1242
                                       let q1251 := RankCircuits.Cash.Proof.leaf ⟨0, 59399999994984, 0⟩ q322
                                       have q1252 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1249 q1248 (@RankCircuits.Cash.Proof.aj ℝ q7 q1250 q1251)
                                       let q1253 := RankCircuits.Cash.Proof.node q1230 q1245
                                       let q1254 := RankCircuits.Cash.Proof.node q1250 q1251
                                       have q1255 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1230 q1245) q1252 (@RankCircuits.Cash.Proof.aj ℝ q7 q1253 q1254)
                                       let q1256 := RankCircuits.Cash.Proof.node q1253 q1254
                                       have q1257 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1255 (@RankCircuits.Cash.Proof.aj ℝ q7 q1256 q1129)
                                       have q1258 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1256 q1129) q1235
                                       have q1259 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1257 q1258
                                       have q1260 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1238 (RankCircuits.Cash.Proof.heqMul _ _ _ q558 q1247) q1259
                                       let q1261 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 25000 RankCircuits.Cash.Proof.eps)
                                       have q1262 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1261
                                       have q1263 := RankCircuits.Cash.Proof.preB p.L _ _ _ 12500 12500 q28
                                       have q1264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1263 rfl
                                       have q1265 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1218 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1266 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1218 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1267 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1261) 1 RankCircuits.Cash.Proof.eps
                                       let q1268 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1267
                                       have q1269 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1266 (@RankCircuits.Cash.Proof.azl ℝ q7 q1268)
                                       have q1270 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1212 q1262 q1264 q1265 q1269
                                       have q1271 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1267 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1266 q1271 q62
                                       have q1273 := RankCircuits.Cash.L.negD _ _ 4 q1272 (RankCircuits.Cash.L.packD _ _ q1270)
                                       have q1274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1218) rfl
                                       have q1275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1267) rfl
                                       let q1276 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1267
                                       have q1277 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1274 q1275 (@RankCircuits.Cash.Proof.aj ℝ q7 q1219 q1276)
                                       have q1278 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q1277 q1273
                                       have q1279 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1219 q1276) RankCircuits.Cash.Proof.Kind.eq q1278
                                       have q1280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3600, 0⟩) (⟨0, 3600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1218) rfl
                                       have q1281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3600, 0⟩) (⟨1800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1267) rfl
                                       let q1282 := RankCircuits.Cash.Proof.leaf ⟨0, 3600, 0⟩ q1218
                                       let q1283 := RankCircuits.Cash.Proof.leaf ⟨1800, 0, 0⟩ q1267
                                       have q1284 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1280 q1281 (@RankCircuits.Cash.Proof.aj ℝ q7 q1282 q1283)
                                       have q1285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨46079999996, 0, 0⟩) (⟨46079999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q580) rfl
                                       have q1286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨46079999996, 0, 0⟩) (⟨0, 46079999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q1287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨46079999996, 0, 0⟩) (⟨0, 46079999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q582) rfl
                                       let q1288 := RankCircuits.Cash.Proof.leaf ⟨0, 46079999996, 0⟩ q375
                                       let q1289 := RankCircuits.Cash.Proof.leaf ⟨0, 46079999996, 0⟩ q582
                                       have q1290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1286 q1287 (@RankCircuits.Cash.Proof.aj ℝ q7 q1288 q1289)
                                       let q1291 := RankCircuits.Cash.Proof.leaf ⟨46079999996, 0, 0⟩ q580
                                       let q1292 := RankCircuits.Cash.Proof.node q1288 q1289
                                       have q1293 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1285 q1290 (@RankCircuits.Cash.Proof.aj ℝ q7 q1291 q1292)
                                       have q1294 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨540509647536959101449627201, 0, 1249⟩) rfl
                                       have q1295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨540509647536959101449627201, 0, 1249⟩) (⟨0, 540509647536959101449627201, 1249⟩) q28 rfl
                                       have q1296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨540509647536959101449627201, 0, 1249⟩) (⟨623832470947320713560000, 0, 0⟩) q485 rfl
                                       have q1297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1295 q1296 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q1298 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q618 q1294 q1297
                                       have q1299 := @RankCircuits.Cash.Proof.aj ℝ q7 q1291 (RankCircuits.Cash.Proof.leaf ⟨623832470947320713560000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       let q1300 := RankCircuits.Cash.Proof.node q1291 (RankCircuits.Cash.Proof.leaf ⟨623832470947320713560000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                       have q1301 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 540509647536959101449627201, 1249⟩ RankCircuits.Cash.Proof.eps) q1300
                                       have q1302 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1299 q1301
                                       have q1303 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 540509647536959101449627201, 1249⟩ RankCircuits.Cash.Proof.eps) q1300) q1292
                                       have q1304 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1302 q1303
                                       have q1305 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q595 q1293) q1298 q1304
                                       have q1306 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1279 q1284) q1305 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1292 _ _ _
                                         (@RankCircuits.Cash.Proof.both ℝ _ q1282 q1283 _ q1300 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1282 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1283 q1300) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q1292))
                                       let q1308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 195 RankCircuits.Cash.Proof.eps)
                                       let q1309 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1308) 1 RankCircuits.Cash.Proof.eps
                                       let q1310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1309
                                       let q1311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 194 RankCircuits.Cash.Proof.eps)
                                       let q1312 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1311) 1 RankCircuits.Cash.Proof.eps
                                       let q1313 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)
                                       let q1314 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1313) 1 RankCircuits.Cash.Proof.eps
                                       let q1315 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1314
                                       let q1316 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1310 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1312)) q1315
                                       have q1317 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1311
                                       have q1318 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1313
                                       have q1319 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1308
                                       have q1320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 194 1 q28) rfl
                                       let q1321 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1312
                                       let q1322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1314
                                       have q1323 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1314 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1324 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1312 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1325 := @RankCircuits.Cash.Proof.left1 ℝ _ q1310 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1312) q1321 RankCircuits.Cash.Proof.z q1310 q1324 (@RankCircuits.Cash.Proof.azr ℝ q7 q1310)
                                       have q1326 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1325 q1323 (@RankCircuits.Cash.Proof.azr ℝ q7 q1310)
                                       have q1327 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1317 q1318 q1319 q1320 (@RankCircuits.Cash.Proof.aj ℝ q7 q1321 q1322) q1326
                                       have q1329 := RankCircuits.Cash.Proof.preB p.L _ _ _ 195 195 q28
                                       have q1330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1329 rfl
                                       let q1332 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 390 RankCircuits.Cash.Proof.eps)
                                       have q1333 := RankCircuits.Cash.Proof.preB p.L _ _ _ 390 390 q28
                                       have q1334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1333 rfl
                                       have q1335 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1330)
                                       let q1337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 780 RankCircuits.Cash.Proof.eps)
                                       have q1338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 780 1 q28) rfl
                                       let q1340 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 781 RankCircuits.Cash.Proof.eps)
                                       have q1341 := RankCircuits.Cash.Proof.preB p.L _ _ _ 781 781 q28
                                       have q1342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1341 rfl
                                       let q1344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 1562 RankCircuits.Cash.Proof.eps)
                                       have q1345 := RankCircuits.Cash.Proof.preB p.L _ _ _ 1562 1562 q28
                                       have q1346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1345 rfl
                                       have q1347 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1342)
                                       let q1349 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3124 RankCircuits.Cash.Proof.eps)
                                       have q1350 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3124 1 q28
                                       have q1351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1350 rfl
                                       let q1353 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3125 RankCircuits.Cash.Proof.eps)
                                       have q1354 := RankCircuits.Cash.Proof.preB p.L _ _ _ 3125 3125 q28
                                       have q1355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1354 rfl
                                       have q1357 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1355)
                                       have q1359 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1214)
                                       have q1361 := RankCircuits.Cash.Proof.preB p.L _ _ _ 25000 25000 q28
                                       have q1362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1361 rfl
                                       have q1363 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1264)
                                       let q1365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 50000 RankCircuits.Cash.Proof.eps)
                                       have q1366 := RankCircuits.Cash.Proof.preB p.L _ _ _ 50000 50000 q28
                                       have q1367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1366 rfl
                                       have q1368 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1362)
                                       let q1370 := p.L ^ 100000
                                       have q1371 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q1370)
                                       let q1373 := q1370⁻¹
                                       let q1374 := RankCircuits.Cash.Proof.pre q1373 1 RankCircuits.Cash.Proof.eps
                                       have q1375 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1374 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1376 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q1373) q1375
                                       have q1377 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1374)
                                       have q1378 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q1376 q1377
                                       let q1381 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1374
                                       have q1382 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 p.L)
                                       have q1383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 1 1 q28) rfl
                                       have q1384 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1382 q1383
                                       have q1385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 2 1 q28) rfl
                                       have q1386 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1384 (@RankCircuits.Cash.Proof.normAtom ℝ q7 p.L) q1385
                                       have q1387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 3 3 q28) rfl
                                       have q1388 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1386 q1387
                                       have q1389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 6 6 q28) rfl
                                       have q1390 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1388 q1389
                                       have q1391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 12 12 q28) rfl
                                       have q1392 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1390 q1391
                                       have q1393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 24 24 q28) rfl
                                       have q1394 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1392 q1393
                                       have q1395 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1394 q1195
                                       have q1396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 96 1 q28) rfl
                                       have q1397 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1395 (@RankCircuits.Cash.Proof.normAtom ℝ q7 p.L) q1396
                                       have q1398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB p.L _ _ _ 97 97 q28) rfl
                                       have q1399 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1397 q1398
                                       have q1400 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1399 (@RankCircuits.Cash.Proof.normAtom ℝ q7 p.L) q1320
                                       have q1401 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1400 q1330
                                       have q1402 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1401 q1334
                                       have q1403 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1402 (@RankCircuits.Cash.Proof.normAtom ℝ q7 p.L) q1338
                                       have q1404 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1403 q1342
                                       have q1405 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1404 q1346
                                       have q1406 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1405 (@RankCircuits.Cash.Proof.normAtom ℝ q7 p.L) q1351
                                       have q1407 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1406 q1355
                                       have q1408 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1407 q1214
                                       have q1409 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1408 q1264
                                       have q1410 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1409 q1362
                                       have q1411 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1410 q1367
                                       have q1412 := RankCircuits.Cash.Proof.invOther _ _ _ _ q1411 q1411 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q1373)
                                       have q1413 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q1370⁻¹)
                                       have q1414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q1374) (@Eq.refl Bool true)
                                       have q1415 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q1373 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1381 q1381 (@RankCircuits.Cash.Proof.normOne ℝ q7)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q7 q1373) q1414
                                       have q1416 := @Eq.trans ℝ (1 / q1370) (1 * q1373) q1381 (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 q1370) q1415
                                       let q1417 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                       have q1418 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1417 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1419 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q1418
                                       have q1420 := @RankCircuits.Cash.Proof.ajs ℝ q7 q1381 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1417)
                                       have q1421 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1416 q1419 q1420
                                       have q1422 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1421 (And.right (Stage.s_rule p))
                                       have q1423 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1417 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1424 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1423 q1375 q62
                                       have q1425 := RankCircuits.Cash.L.negD _ _ 5 q1424 (RankCircuits.Cash.L.packD _ _ q1422)
                                       let q1426 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1417
                                       have q1427 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1426
                                       have q1428 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1374 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1429 := @RankCircuits.Cash.Proof.left1 ℝ _ q1426 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1374) q1381 RankCircuits.Cash.Proof.z q1426 q1428 (@RankCircuits.Cash.Proof.azr ℝ q7 q1426)
                                       let q1430 := RankCircuits.Cash.Proof.pre (Real.log q1370⁻¹) 1 RankCircuits.Cash.Proof.eps
                                       have q1431 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1430 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q1432 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1426) 1 RankCircuits.Cash.Proof.eps
                                       let q1433 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1432
                                       have q1434 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1431 (@RankCircuits.Cash.Proof.azr ℝ q7 q1433)
                                       let q1435 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1430
                                       let q1436 := RankCircuits.Cash.Proof.node q1433 q1435
                                       have q1438 := fun (q1380 : RankCircuits.Cash.L.D q1381 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1427 (RankCircuits.Cash.L.linkGiven _ _ _ q1412 q1413) q1429 q1434 1 _ 6 _
                                         (RankCircuits.Cash.L.packD _ _ q424) q1380 q1425 (@RankCircuits.Cash.L.topD ℝ q7 q1436) (@Eq.refl Bool true)
                                       have q1439 := RankCircuits.Cash.L.negD _ _ _ q1375 (RankCircuits.Cash.L.refute _ _ q1438)
                                       have q1441 := fun (q1372 : q1373 ≤ 0) => have q1379 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1378 q1372 :); have q1440 := (RankCircuits.Cash.L.intersect _ 5 2
                                         (RankCircuits.Cash.L.packD _ _ q1379) q1439 :); (RankCircuits.Cash.L.botD _ q1440 :)
                                       have q1443 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps))
                                       have q1444 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1411 q63 q1443
                                       have q1448 := fun (q1369 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 100000 RankCircuits.Cash.Proof.eps)) 6) => have q1447 := (fun
                                         (q1442 : 0 < q1370) => have q1445 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1444 q1442 :); have q1446 := (RankCircuits.Cash.L.intersect _ 1 _
                                         (RankCircuits.Cash.L.packD _ _ q1445) q1369 :); (RankCircuits.Cash.L.botD _ q1446 :) :); (Or.elim (And.left q1371) q1441 q1447 :)
                                       have q1450 := fun (q1364 : RankCircuits.Cash.L.D q1365 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1367 _ 5 _ q1364 q1368 (RankCircuits.Cash.L.refute _ _ q1448) rfl
                                       have q1452 := fun (q1360 : RankCircuits.Cash.L.D q1261 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1362 _ 5 _ q1360 q1363 (RankCircuits.Cash.L.refute _ _ q1450) rfl
                                       have q1454 := fun (q1358 : RankCircuits.Cash.L.D q1211 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1264 _ 5 _ q1358 q1359 (RankCircuits.Cash.L.refute _ _ q1452) rfl
                                       have q1456 := fun (q1356 : RankCircuits.Cash.L.D q1209 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1214 _ 5 _ q1356 q1357 (RankCircuits.Cash.L.refute _ _ q1454) rfl
                                       have q1458 := fun (q1352 : RankCircuits.Cash.L.D q1353 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1355 _ _ _ q1352 (@RankCircuits.Cash.L.topD ℝ q7 q1353)
                                         (RankCircuits.Cash.L.refute _ _ q1456) rfl
                                       have q1460 := fun (q1348 : RankCircuits.Cash.L.D q1349 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1351 _ _ _ q1348 (@RankCircuits.Cash.L.topD ℝ q7 q1313)
                                         (RankCircuits.Cash.L.refute _ _ q1458) rfl
                                       have q1461 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1346)
                                       have q1462 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1460) q1461
                                       have q1464 := fun (q1343 : RankCircuits.Cash.L.D q1344 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1346 _ 5 _ q1343 q1347 q1462 rfl
                                       have q1466 := fun (q1339 : RankCircuits.Cash.L.D q1340 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1342 _ _ _ q1339 (@RankCircuits.Cash.L.topD ℝ q7 q1340)
                                         (RankCircuits.Cash.L.refute _ _ q1464) rfl
                                       have q1468 := fun (q1336 : RankCircuits.Cash.L.D q1337 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1338 _ _ _ q1336 (@RankCircuits.Cash.L.topD ℝ q7 q1313)
                                         (RankCircuits.Cash.L.refute _ _ q1466) rfl
                                       have q1469 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1334)
                                       have q1470 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q1468) q1469
                                       have q1472 := fun (q1331 : RankCircuits.Cash.L.D q1332 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1334 _ 5 _ q1331 q1335 q1470 rfl
                                       have q1474 := fun (q1328 : RankCircuits.Cash.L.D q1308 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1330 _ _ _ q1328 (@RankCircuits.Cash.L.topD ℝ q7 q1308)
                                         (RankCircuits.Cash.L.refute _ _ q1472) rfl
                                       have q1476 := fun (q1307 : RankCircuits.Cash.L.D q1316 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1327 (RankCircuits.Cash.L.refute _ _ q1474) q1307
                                       have q1477 := @RankCircuits.Cash.L.unpackD ℝ q7 q1316 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1476)
                                       have q1478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨230400, 0, 0⟩) (⟨0, 230400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1314) rfl
                                       have q1479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨230400, 0, 0⟩) (⟨230400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1309) (@Eq.refl Bool true)
                                       have q1480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨230400, 0, 0⟩) (⟨0, 230400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1312) (@Eq.refl Bool true)
                                       let q1481 := RankCircuits.Cash.Proof.leaf ⟨230400, 0, 0⟩ q1309
                                       let q1482 := RankCircuits.Cash.Proof.leaf ⟨0, 230400, 0⟩ q1312
                                       have q1483 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1479 q1480 (@RankCircuits.Cash.Proof.aj ℝ q7 q1481 q1482)
                                       let q1484 := RankCircuits.Cash.Proof.leaf ⟨0, 230400, 0⟩ q1314
                                       have q1485 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1481 q1482) q1484
                                       have q1486 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1483 q1478 q1485
                                       let q1487 := RankCircuits.Cash.Proof.leaf ⟨1799999999848, 0, 0⟩ q546
                                       let q1488 := RankCircuits.Cash.Proof.node q1487 q1481
                                       let q1489 := RankCircuits.Cash.Proof.leaf ⟨0, 3599999999696, 0⟩ q626
                                       have q1490 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1487 q1481) (@RankCircuits.Cash.Proof.aj ℝ q7 q1488 q1489)
                                       let q1491 := RankCircuits.Cash.Proof.node q1488 q1489
                                       have q1492 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1490 (@RankCircuits.Cash.Proof.aj ℝ q7 q1491 q1482)
                                       have q1493 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1491 q1482) q1484
                                       have q1494 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1492 q1493
                                       have q1495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1799999999848, 0, 0⟩) (⟨1799999999848, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q546) rfl
                                       have q1496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1799999999848, 0, 0⟩) (⟨0, 3599999999696, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q626) rfl
                                       have q1497 := @RankCircuits.Cash.Proof.mulL ℝ _ q550 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q626) (RankCircuits.Cash.Proof.leaf ⟨1799999999848, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1487 q1489
                                         (RankCircuits.Cash.Proof.node q1487 q1489) q1495 q1496 (@RankCircuits.Cash.Proof.aj ℝ q7 q1487 q1489)
                                       have q1498 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q631 q1497) (RankCircuits.Cash.Proof.heqMul _ _ _ q1477 q1486) q1494
                                       let q1500 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q417) 1 RankCircuits.Cash.Proof.eps
                                       let q1501 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1500
                                       let q1502 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q419) 1 RankCircuits.Cash.Proof.eps
                                       let q1503 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1432
                                       let q1504 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1501 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1502)) q1503
                                       have q1505 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q419
                                       have q1506 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q417
                                       let q1507 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1502
                                       have q1508 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1432 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1509 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1502 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1510 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1509 (@RankCircuits.Cash.Proof.azr ℝ q7 q1501)
                                       have q1511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1510 q1508 (@RankCircuits.Cash.Proof.azr ℝ q7 q1501)
                                       have q1512 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1505 q1427 q1506 q96 (@RankCircuits.Cash.Proof.aj ℝ q7 q1507 q1433) q1511
                                       have q1513 := @RankCircuits.Cash.L.weaken ℝ _ q417 1 3 rfl (RankCircuits.Cash.L.refute _ _ q432)
                                       have q1515 := fun (q1499 : RankCircuits.Cash.L.D q1504 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1512 q1513 q1499
                                       have q1516 := @RankCircuits.Cash.L.unpackD ℝ q7 q1504 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1515)
                                       have q1517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1432) rfl
                                       have q1518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1500) (@Eq.refl Bool true)
                                       have q1519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1502) rfl
                                       let q1520 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1500
                                       let q1521 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1502
                                       have q1522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1518 q1519 (@RankCircuits.Cash.Proof.aj ℝ q7 q1520 q1521)
                                       let q1523 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1432
                                       have q1524 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1520 q1521) q1523
                                       have q1525 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1522 q1517 q1524
                                       let q1526 := RankCircuits.Cash.Proof.node q1488 q1520
                                       have q1527 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1488 q1520) (@RankCircuits.Cash.Proof.aj ℝ q7 q1526 q1489)
                                       let q1528 := RankCircuits.Cash.Proof.node q1526 q1489
                                       let q1529 := RankCircuits.Cash.Proof.node q1482 q1521
                                       have q1530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1527 (@RankCircuits.Cash.Proof.aj ℝ q7 q1482 q1521) (@RankCircuits.Cash.Proof.aj ℝ q7 q1528 q1529)
                                       have q1531 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1528 q1529) (RankCircuits.Cash.Proof.node q1523 q1484)
                                       have q1532 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1530 (@RankCircuits.Cash.Proof.ajs ℝ q7 q1484 q1523) q1531
                                       have q1533 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1498 (RankCircuits.Cash.Proof.heqMul _ _ _ q1516 q1525) q1532
                                       let q1535 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1340) 1 RankCircuits.Cash.Proof.eps
                                       let q1536 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1535
                                       let q1537 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1337) 1 RankCircuits.Cash.Proof.eps
                                       let q1538 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1536 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1537)) q1315
                                       have q1539 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1337
                                       have q1540 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1340
                                       let q1541 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1537
                                       have q1542 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1537 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1543 := @RankCircuits.Cash.Proof.left1 ℝ _ q1536 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1537) q1541 RankCircuits.Cash.Proof.z q1536 q1542 (@RankCircuits.Cash.Proof.azr ℝ q7 q1536)
                                       have q1544 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1543 q1323 (@RankCircuits.Cash.Proof.azr ℝ q7 q1536)
                                       have q1545 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1539 q1318 q1540 q1338 (@RankCircuits.Cash.Proof.aj ℝ q7 q1541 q1322) q1544
                                       have q1547 := fun (q1534 : RankCircuits.Cash.L.D q1538 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1545 (RankCircuits.Cash.L.refute _ _ q1466) q1534
                                       have q1548 := @RankCircuits.Cash.L.unpackD ℝ q7 q1538 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1547)
                                       have q1549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨57600, 0, 0⟩) (⟨0, 57600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1314) rfl
                                       have q1550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨57600, 0, 0⟩) (⟨57600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1535) (@Eq.refl Bool true)
                                       have q1551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨57600, 0, 0⟩) (⟨0, 57600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1537) (@Eq.refl Bool true)
                                       let q1552 := RankCircuits.Cash.Proof.leaf ⟨57600, 0, 0⟩ q1535
                                       let q1553 := RankCircuits.Cash.Proof.leaf ⟨0, 57600, 0⟩ q1537
                                       have q1554 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1550 q1551 (@RankCircuits.Cash.Proof.aj ℝ q7 q1552 q1553)
                                       let q1555 := RankCircuits.Cash.Proof.leaf ⟨0, 57600, 0⟩ q1314
                                       have q1556 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1552 q1553) q1555
                                       have q1557 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1554 q1549 q1556
                                       have q1558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3599999999696, 0, 0⟩) (⟨3599999999696, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q626) rfl
                                       have q1559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3599999999696, 0, 0⟩) (⟨0, 7199999999392, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q638) rfl
                                       let q1560 := RankCircuits.Cash.Proof.leaf ⟨3599999999696, 0, 0⟩ q626
                                       let q1561 := RankCircuits.Cash.Proof.leaf ⟨0, 7199999999392, 0⟩ q638
                                       have q1562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1558 q1559 (@RankCircuits.Cash.Proof.aj ℝ q7 q1560 q1561)
                                       let q1563 := RankCircuits.Cash.Proof.node q1560 q1552
                                       let q1564 := RankCircuits.Cash.Proof.node q1553 q1561
                                       have q1565 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1560 q1552) (@RankCircuits.Cash.Proof.ajs ℝ q7 q1561 q1553) (@RankCircuits.Cash.Proof.aj ℝ q7 q1563 q1564)
                                       have q1566 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1563 q1564) q1555
                                       have q1567 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1565 q1566
                                       have q1568 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q644 q1562) (RankCircuits.Cash.Proof.heqMul _ _ _ q1548 q1557) q1567
                                       have q1569 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q626 (⟨0, 3599999999696, 0⟩) (⟨3599999999696, 0, 0⟩) rfl
                                       have q1570 := @RankCircuits.Cash.Proof.right0 ℝ _ q1560 q1552 q1489 RankCircuits.Cash.Proof.z q1552 q1569 (@RankCircuits.Cash.Proof.azl ℝ q7 q1552)
                                       let q1571 := RankCircuits.Cash.Proof.node q1526 q1552
                                       have q1572 := @RankCircuits.Cash.Proof.left1 ℝ _ q1526 q1489 q1563 q1552 q1571 q1570 (@RankCircuits.Cash.Proof.aj ℝ q7 q1526 q1552)
                                       let q1573 := RankCircuits.Cash.Proof.node q1553 q1482
                                       let q1574 := RankCircuits.Cash.Proof.node q1521 q1561
                                       have q1575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1482 q1553) (@RankCircuits.Cash.Proof.aj ℝ q7 q1521 q1561) (@RankCircuits.Cash.Proof.aj ℝ q7 q1573 q1574)
                                       let q1576 := RankCircuits.Cash.Proof.node q1573 q1574
                                       have q1577 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1572 q1575 (@RankCircuits.Cash.Proof.aj ℝ q7 q1571 q1576)
                                       have q1578 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1314 (⟨0, 230400, 0⟩) (⟨0, 57600, 0⟩) (⟨0, 288000, 0⟩) rfl
                                       let q1579 := RankCircuits.Cash.Proof.leaf ⟨0, 288000, 0⟩ q1314
                                       have q1580 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1578 (@RankCircuits.Cash.Proof.aj ℝ q7 q1523 q1579)
                                       let q1581 := RankCircuits.Cash.Proof.node q1523 q1579
                                       have q1582 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1571 q1576) q1581
                                       have q1583 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1577 q1580 q1582
                                       have q1584 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1533 q1568 q1583
                                       let q1585 := RankCircuits.Cash.Proof.node q1283 q1300
                                       let q1586 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 540509647536959101449627201, 1249⟩ RankCircuits.Cash.Proof.eps) q1282
                                       let q1587 := RankCircuits.Cash.Proof.node q1585 q1571
                                       have q1588 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1585 q1571) (@RankCircuits.Cash.Proof.aj ℝ q7 q1586 q1587)
                                       let q1589 := RankCircuits.Cash.Proof.node q1521 q1288
                                       let q1590 := RankCircuits.Cash.Proof.node q1561 q1289
                                       have q1591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1288 q1521) (@RankCircuits.Cash.Proof.ajs ℝ q7 q1289 q1561) (@RankCircuits.Cash.Proof.aj ℝ q7 q1589 q1590)
                                       let q1592 := RankCircuits.Cash.Proof.node q1589 q1590
                                       have q1593 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1591 (@RankCircuits.Cash.Proof.aj ℝ q7 q1573 q1592)
                                       let q1594 := RankCircuits.Cash.Proof.node q1586 q1587
                                       let q1595 := RankCircuits.Cash.Proof.node q1573 q1592
                                       have q1596 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1588 q1593 (@RankCircuits.Cash.Proof.aj ℝ q7 q1594 q1595)
                                       have q1597 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1594 q1595) q1581
                                       have q1598 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1596 q1597
                                       have q1599 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1306 q1584 q1598
                                       have q1600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 28799999997568, 0⟩) (⟨0, 28799999997568, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q732) rfl
                                       have q1601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 28799999997568, 0⟩) (⟨0, 28799999997568, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q1602 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 28799999997568, 0⟩) (⟨28799999997568, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q731) rfl
                                       have q1603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1601 q1602 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1604 := RankCircuits.Cash.Proof.leaf ⟨0, 28799999997568, 0⟩ q322
                                       let q1605 := RankCircuits.Cash.Proof.leaf ⟨28799999997568, 0, 0⟩ q731
                                       let q1606 := RankCircuits.Cash.Proof.leaf ⟨0, 28799999997568, 0⟩ q732
                                       have q1607 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1604 q1605) q1606
                                       have q1608 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1603 q1600 q1607
                                       have q1609 := RankCircuits.Cash.Proof.preB q3 _ _ _ 2500 2500 q28
                                       have q1610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1609 rfl
                                       let q1611 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2500 RankCircuits.Cash.Proof.eps)
                                       have q1612 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1611
                                       let q1613 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5000 RankCircuits.Cash.Proof.eps)
                                       have q1614 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1613
                                       let q1615 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1611) 1 RankCircuits.Cash.Proof.eps
                                       have q1616 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1615 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1617 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1615 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1618 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1613) 1 RankCircuits.Cash.Proof.eps
                                       let q1619 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1618
                                       have q1620 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1617 (@RankCircuits.Cash.Proof.azr ℝ q7 q1619)
                                       have q1621 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1612 q1614 q1610 q1616 q1620
                                       have q1622 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1621)
                                       have q1623 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨90000000, 0, 0⟩) (⟨90000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1618) (@Eq.refl Bool true)
                                       have q1624 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨90000000, 0, 0⟩) (⟨0, 180000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1615) (@Eq.refl Bool true)
                                       let q1625 := RankCircuits.Cash.Proof.leaf ⟨90000000, 0, 0⟩ q1618
                                       let q1626 := RankCircuits.Cash.Proof.leaf ⟨0, 180000000, 0⟩ q1615
                                       have q1627 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1623 q1624 (@RankCircuits.Cash.Proof.aj ℝ q7 q1625 q1626)
                                       have q1628 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q750 q1608) (RankCircuits.Cash.Proof.heqMul _ _ _ q1622 q1627)
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ q1606 q1625 q1626 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q1604 q1605 q1625 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1605 q1625)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q1604 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q1606 q1626) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1629 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨449999999962, 0, 0⟩) (⟨449999999962, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q377) rfl
                                       have q1630 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨449999999962, 0, 0⟩) (⟨0, 899999999924, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q662) rfl
                                       let q1631 := RankCircuits.Cash.Proof.leaf ⟨449999999962, 0, 0⟩ q377
                                       let q1632 := RankCircuits.Cash.Proof.leaf ⟨0, 899999999924, 0⟩ q662
                                       have q1633 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1629 q1630 (@RankCircuits.Cash.Proof.aj ℝ q7 q1631 q1632)
                                       let q1634 := RankCircuits.Cash.Proof.node q1605 q1625
                                       let q1635 := RankCircuits.Cash.Proof.node q1631 q1634
                                       have q1636 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1631 q1634) (@RankCircuits.Cash.Proof.aj ℝ q7 q1604 q1635)
                                       let q1637 := RankCircuits.Cash.Proof.node q1626 q1606
                                       let q1638 := RankCircuits.Cash.Proof.node q1632 q1637
                                       have q1639 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1604 q1635) q1638
                                       have q1640 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1636 (@RankCircuits.Cash.Proof.aj ℝ q7 q1632 q1637) q1639
                                       have q1641 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q667 q1633) q1628 q1640
                                       have q1642 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨224999999981000, 0, 0⟩) (⟨0, 28799999997568, 0⟩) (⟨196199999983432, 0, 0⟩) rfl
                                       let q1643 := RankCircuits.Cash.Proof.leaf ⟨196199999983432, 0, 0⟩ q322
                                       have q1644 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1642 (@RankCircuits.Cash.Proof.aj ℝ q7 q1643 q1635)
                                       let q1645 := RankCircuits.Cash.Proof.leaf ⟨0, 224999999981000, 0⟩ q309
                                       let q1646 := RankCircuits.Cash.Proof.node q1643 q1635
                                       have q1647 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1644 (@RankCircuits.Cash.Proof.aj ℝ q7 q1645 q1646)
                                       have q1648 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1645 q1646) q1638
                                       have q1649 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1647 q1648
                                       have q1650 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 224999999981000, 0⟩) (⟨0, 224999999981000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q309) rfl
                                       have q1651 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 224999999981000, 0⟩) (⟨224999999981000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q1652 := @RankCircuits.Cash.Proof.aj ℝ q7 q1645 (RankCircuits.Cash.Proof.leaf ⟨224999999981000, 0, 0⟩ q322)
                                       have q1653 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1650 q1651 q1652
                                       have q1654 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q655 q1653) q1641 q1649
                                       have q1655 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 540509647536959101449627201, 1249⟩ RankCircuits.Cash.Proof.eps) q1645
                                       let q1656 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 540509647536959101449627201, 1249⟩ RankCircuits.Cash.Proof.eps) q1645
                                       have q1657 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1655 (@RankCircuits.Cash.Proof.aj ℝ q7 q1656 q1282)
                                       let q1658 := RankCircuits.Cash.Proof.node q1656 q1282
                                       let q1659 := RankCircuits.Cash.Proof.node q1587 q1646
                                       have q1660 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1657 (@RankCircuits.Cash.Proof.aj ℝ q7 q1587 q1646) (@RankCircuits.Cash.Proof.aj ℝ q7 q1658 q1659)
                                       let q1661 := RankCircuits.Cash.Proof.node q1658 q1659
                                       have q1662 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1660 (@RankCircuits.Cash.Proof.aj ℝ q7 q1661 q1595)
                                       let q1663 := RankCircuits.Cash.Proof.node q1626 q1579
                                       have q1664 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1579 q1626) (@RankCircuits.Cash.Proof.aj ℝ q7 q1663 q1606)
                                       let q1665 := RankCircuits.Cash.Proof.node q1523 q1632
                                       let q1666 := RankCircuits.Cash.Proof.node q1663 q1606
                                       have q1667 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1523 q1632) q1664 (@RankCircuits.Cash.Proof.aj ℝ q7 q1665 q1666)
                                       have q1668 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1661 q1595) (RankCircuits.Cash.Proof.node q1665 q1666)
                                       have q1669 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1662 q1667 q1668
                                       have q1670 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1599 q1654 q1669
                                       have q1671 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1218 (⟨3600, 0, 0⟩) (⟨0, 3600, 0⟩) rfl
                                       have q1672 := @RankCircuits.Cash.Proof.left1 ℝ _ q1206 q1225 q1282 RankCircuits.Cash.Proof.z q1206 q1671 (@RankCircuits.Cash.Proof.azr ℝ q7 q1206)
                                       have q1673 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q309 (⟨224999999981000, 0, 0⟩) (⟨0, 224999999981000, 0⟩) rfl
                                       have q1674 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨540509647536959101449625951, 0, 1249⟩) (⟨0, 540509647536959101449627201, 1249⟩) (⟨0, 1, 0⟩) rfl
                                       have q1675 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1151
                                       let q1676 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1151
                                       have q1677 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨540509647536959101449625951, 0, 1249⟩ RankCircuits.Cash.Proof.eps) q1151 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 540509647536959101449627201, 1249⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1676 q1674 q1675
                                       have q1678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1677 q1673 (@RankCircuits.Cash.Proof.azr ℝ q7 q1676)
                                       have q1679 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1678 q1672 (@RankCircuits.Cash.Proof.aj ℝ q7 q1676 q1206)
                                       let q1680 := RankCircuits.Cash.Proof.node q1676 q1206
                                       have q1681 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1679 (@RankCircuits.Cash.Proof.aj ℝ q7 q1680 q1245)
                                       have q1682 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q546 (⟨0, 1799999999848, 0⟩) (⟨1799999999848, 0, 0⟩) rfl
                                       have q1683 := @RankCircuits.Cash.Proof.right0 ℝ _ q1487 q1481 q1242 RankCircuits.Cash.Proof.z q1481 q1682 (@RankCircuits.Cash.Proof.azl ℝ q7 q1481)
                                       let q1684 := RankCircuits.Cash.Proof.node q1481 q1520
                                       have q1685 := @RankCircuits.Cash.Proof.right0 ℝ _ q1488 q1520 q1242 q1481 q1684 q1683 (@RankCircuits.Cash.Proof.aj ℝ q7 q1481 q1520)
                                       have q1686 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1685 (@RankCircuits.Cash.Proof.aj ℝ q7 q1684 q1552)
                                       have q1687 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 623832470947320713560000, 0⟩) (⟨623832470947320713560000, 0, 0⟩) rfl
                                       have q1688 := @RankCircuits.Cash.Proof.right1 ℝ _ q1291 (RankCircuits.Cash.Proof.leaf ⟨623832470947320713560000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 623832470947320713560000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q1291 q1687 (@RankCircuits.Cash.Proof.azr ℝ q7 q1291)
                                       have q1689 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1688 (@RankCircuits.Cash.Proof.aj ℝ q7 q1283 q1291)
                                       let q1690 := RankCircuits.Cash.Proof.node q1283 q1291
                                       let q1691 := RankCircuits.Cash.Proof.node q1684 q1552
                                       have q1692 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1689 q1686 (@RankCircuits.Cash.Proof.aj ℝ q7 q1690 q1691)
                                       have q1693 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨0, 59399999994984, 0⟩) (⟨196199999983432, 0, 0⟩) (⟨136799999988448, 0, 0⟩) rfl
                                       let q1694 := RankCircuits.Cash.Proof.leaf ⟨136799999988448, 0, 0⟩ q322
                                       have q1695 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1693 (@RankCircuits.Cash.Proof.aj ℝ q7 q1694 q1635)
                                       let q1696 := RankCircuits.Cash.Proof.node q1690 q1691
                                       let q1697 := RankCircuits.Cash.Proof.node q1694 q1635
                                       have q1698 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1692 q1695 (@RankCircuits.Cash.Proof.aj ℝ q7 q1696 q1697)
                                       have q1699 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1681 q1698 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1700 := RankCircuits.Cash.Proof.node q1553 q1129
                                       have q1701 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1129 q1553) (@RankCircuits.Cash.Proof.aj ℝ q7 q1700 q1482)
                                       let q1702 := RankCircuits.Cash.Proof.node q1700 q1482
                                       have q1703 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1701 (@RankCircuits.Cash.Proof.aj ℝ q7 q1702 q1592)
                                       let q1704 := RankCircuits.Cash.Proof.node q1680 q1245
                                       have q1705 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1704 (RankCircuits.Cash.Proof.node q1696 q1697)) (RankCircuits.Cash.Proof.node q1702 q1592)
                                       have q1706 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1699 q1703 q1705
                                       let q1707 := RankCircuits.Cash.Proof.node q1226 q1632
                                       have q1708 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1226 q1632) (@RankCircuits.Cash.Proof.aj ℝ q7 q1207 q1707)
                                       let q1709 := RankCircuits.Cash.Proof.node q1207 q1707
                                       have q1710 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1708 (@RankCircuits.Cash.Proof.aj ℝ q7 q1523 q1709)
                                       let q1711 := RankCircuits.Cash.Proof.node q1149 q1606
                                       have q1712 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1149 q1606) (@RankCircuits.Cash.Proof.aj ℝ q7 q1663 q1711)
                                       have q1713 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1523 q1709) (RankCircuits.Cash.Proof.node q1663 q1711)
                                       have q1714 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1710 q1712 q1713
                                       have q1715 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1706 q1714 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q1716 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1260 q1670 q1715
                                       have q1717 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1332
                                       let q1718 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1332) 1 RankCircuits.Cash.Proof.eps
                                       have q1719 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1718 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1720 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1718 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1721 := @RankCircuits.Cash.Proof.left1 ℝ _ q1541 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1718) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1718) RankCircuits.Cash.Proof.z q1541 q1720
                                         (@RankCircuits.Cash.Proof.azr ℝ q7 q1541)
                                       have q1722 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1717 q1539 q1334 q1719 q1721
                                       have q1723 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1722)
                                       have q1724 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨57600, 0, 0⟩) (⟨57600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1537) rfl
                                       have q1725 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨57600, 0, 0⟩) (⟨0, 115200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1718) (@Eq.refl Bool true)
                                       let q1726 := RankCircuits.Cash.Proof.leaf ⟨57600, 0, 0⟩ q1537
                                       let q1727 := RankCircuits.Cash.Proof.leaf ⟨0, 115200, 0⟩ q1718
                                       have q1728 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1724 q1725 (@RankCircuits.Cash.Proof.aj ℝ q7 q1726 q1727)
                                       have q1729 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q413
                                       have q1730 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q411
                                       let q1731 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q413) 1 RankCircuits.Cash.Proof.eps
                                       have q1732 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1731 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1733 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1731 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1734 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q411) 1 RankCircuits.Cash.Proof.eps
                                       let q1735 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1734
                                       have q1736 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1733 (@RankCircuits.Cash.Proof.azr ℝ q7 q1735)
                                       have q1737 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1729 q1730 q102 q1732 q1736
                                       have q1738 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1737)
                                       have q1739 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1734) (@Eq.refl Bool true)
                                       have q1740 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1731) (@Eq.refl Bool true)
                                       let q1741 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1734
                                       let q1742 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1731
                                       have q1743 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1739 q1740 (@RankCircuits.Cash.Proof.aj ℝ q7 q1741 q1742)
                                       have q1744 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1723 q1728) (RankCircuits.Cash.Proof.heqMul _ _ _ q1738 q1743)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q1726 q1727 q1741 q1742 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1726 q1741) (@RankCircuits.Cash.Proof.ajs ℝ _ q1727 q1742) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1745 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1744 q831 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q451 q828 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q451)
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ _ q828) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q1746 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q415
                                       have q1747 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1500 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1748 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1500 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1749 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q415) 1 RankCircuits.Cash.Proof.eps
                                       let q1750 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1749
                                       have q1751 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1748 (@RankCircuits.Cash.Proof.azl ℝ q7 q1750)
                                       have q1752 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1506 q1746 q98 q1747 q1751
                                       have q1753 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1749 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1754 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1748 q1753 q62
                                       have q1755 := RankCircuits.Cash.L.negD _ _ 4 q1754 (RankCircuits.Cash.L.packD _ _ q1752)
                                       have q1756 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1500) rfl
                                       have q1757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1749) rfl
                                       let q1758 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1749
                                       have q1759 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1756 q1757 (@RankCircuits.Cash.Proof.aj ℝ q7 q1501 q1758)
                                       have q1760 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q1759 q1755
                                       have q1761 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1501 q1758) RankCircuits.Cash.Proof.Kind.eq q1760
                                       have q1762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1500) rfl
                                       have q1763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1749) rfl
                                       let q1764 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1500
                                       let q1765 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q1749
                                       have q1766 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1762 q1763 (@RankCircuits.Cash.Proof.aj ℝ q7 q1764 q1765)
                                       let q1768 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q421) 1 RankCircuits.Cash.Proof.eps
                                       let q1769 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1768
                                       let q1770 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q423) 1 RankCircuits.Cash.Proof.eps
                                       let q1771 := RankCircuits.Cash.Proof.node q1769 (RankCircuits.Cash.Proof.node q1503 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1770))
                                       have q1772 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q423
                                       have q1773 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q421
                                       let q1774 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1770
                                       have q1775 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1770 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q1776 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1508 q1775 q62
                                       have q1777 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1776 (@RankCircuits.Cash.Proof.azr ℝ q7 q1769)
                                       have q1778 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1772 q1427 q1773 q90 (@RankCircuits.Cash.Proof.ajs ℝ q7 q1774 q1433) q1777
                                       have q1779 := @RankCircuits.Cash.L.weaken ℝ _ q421 1 3 rfl (RankCircuits.Cash.L.refute _ _ q428)
                                       have q1781 := fun (q1767 : RankCircuits.Cash.L.D q1771 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1778 q1779 q1767
                                       have q1782 := @RankCircuits.Cash.L.unpackD ℝ q7 q1771 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1781)
                                       have q1783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1768) (@Eq.refl Bool true)
                                       have q1784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1432) rfl
                                       have q1785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1770) rfl
                                       have q1786 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1784 q1785 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1787 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1768
                                       let q1788 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1432
                                       let q1789 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1770
                                       let q1790 := RankCircuits.Cash.Proof.node q1788 q1789
                                       have q1791 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1783 q1786 (@RankCircuits.Cash.Proof.aj ℝ q7 q1787 q1790)
                                       have q1792 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7199999999392, 0, 0⟩) (⟨7199999999392, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q840) rfl
                                       have q1793 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨7199999999392, 0, 0⟩) (⟨0, 14399999998784, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q837) rfl
                                       let q1794 := RankCircuits.Cash.Proof.leaf ⟨7199999999392, 0, 0⟩ q840
                                       let q1795 := RankCircuits.Cash.Proof.leaf ⟨0, 14399999998784, 0⟩ q837
                                       have q1796 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1792 q1793 (@RankCircuits.Cash.Proof.aj ℝ q7 q1794 q1795)
                                       let q1797 := RankCircuits.Cash.Proof.node q1794 q1787
                                       have q1798 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1794 q1787) (@RankCircuits.Cash.Proof.aj ℝ q7 q1797 q1795)
                                       have q1799 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1797 q1795) q1790
                                       have q1800 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1798 q1799
                                       have q1801 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q844 q1796) (RankCircuits.Cash.Proof.heqMul _ _ _ q1782 q1791) q1800
                                       let q1802 := RankCircuits.Cash.Proof.node q1765 q1797
                                       have q1803 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1765 q1797) (@RankCircuits.Cash.Proof.aj ℝ q7 q1802 q1795)
                                       let q1804 := RankCircuits.Cash.Proof.node q1802 q1795
                                       have q1805 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1803 (@RankCircuits.Cash.Proof.aj ℝ q7 q1764 q1804)
                                       have q1806 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1764 q1804) q1790
                                       have q1807 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1805 q1806
                                       have q1808 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1761 q1766) q1801 q1807
                                       let q1809 := RankCircuits.Cash.Proof.leaf ⟨0, 115199999990272, 0⟩ q322
                                       let q1810 := RankCircuits.Cash.Proof.leaf ⟨57599999995136, 0, 0⟩ q498
                                       let q1811 := RankCircuits.Cash.Proof.node q1802 q1810
                                       have q1812 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1802 q1810) (@RankCircuits.Cash.Proof.aj ℝ q7 q1811 q1795)
                                       let q1813 := RankCircuits.Cash.Proof.node q1764 q1809
                                       let q1814 := RankCircuits.Cash.Proof.node q1811 q1795
                                       have q1815 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1764 q1809) q1812 (@RankCircuits.Cash.Proof.aj ℝ q7 q1813 q1814)
                                       have q1816 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1813 q1814) q1790
                                       have q1817 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1815 q1816
                                       have q1818 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 115199999990272, 0⟩) (⟨0, 115199999990272, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q1819 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 115199999990272, 0⟩) (⟨57599999995136, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q498) rfl
                                       have q1820 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1818 q1819 (@RankCircuits.Cash.Proof.aj ℝ q7 q1809 q1810)
                                       have q1821 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1808 (RankCircuits.Cash.Proof.heqMul _ _ _ q898 q1820) q1817
                                       let q1822 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1726 q1741) q451
                                       let q1823 := RankCircuits.Cash.Proof.node q1822 q1811
                                       have q1824 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1822 q1811) (@RankCircuits.Cash.Proof.aj ℝ q7 q1823 q1795)
                                       let q1825 := RankCircuits.Cash.Proof.node q1823 q1795
                                       have q1826 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1824 (@RankCircuits.Cash.Proof.aj ℝ q7 q1813 q1825)
                                       let q1827 := RankCircuits.Cash.Proof.node q828 q1788
                                       have q1828 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q828 q1788) (@RankCircuits.Cash.Proof.aj ℝ q7 q1827 q1789)
                                       let q1829 := RankCircuits.Cash.Proof.node q1827 q1789
                                       let q1830 := RankCircuits.Cash.Proof.node q1742 q1727
                                       have q1831 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1828 (@RankCircuits.Cash.Proof.aj ℝ q7 q1829 q1830)
                                       have q1832 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1813 q1825) (RankCircuits.Cash.Proof.node q1829 q1830)
                                       have q1833 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1826 q1831 q1832
                                       have q1834 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1745 q1821 q1833
                                       let q1835 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 97 RankCircuits.Cash.Proof.eps)
                                       have q1836 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1835
                                       let q1837 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1835) 1 RankCircuits.Cash.Proof.eps
                                       have q1838 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1837 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1839 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1837 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1840 := @RankCircuits.Cash.Proof.left1 ℝ _ q1321 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1837) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1837) RankCircuits.Cash.Proof.z q1321 q1839
                                         (@RankCircuits.Cash.Proof.azr ℝ q7 q1321)
                                       have q1841 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1836 q1317 q1398 q1838 q1840
                                       have q1842 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1841)
                                       have q1843 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨230400, 0, 0⟩) (⟨230400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1312) rfl
                                       have q1844 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨230400, 0, 0⟩) (⟨0, 460800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1837) (@Eq.refl Bool true)
                                       let q1845 := RankCircuits.Cash.Proof.leaf ⟨230400, 0, 0⟩ q1312
                                       let q1846 := RankCircuits.Cash.Proof.leaf ⟨0, 460800, 0⟩ q1837
                                       have q1847 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1843 q1844 (@RankCircuits.Cash.Proof.aj ℝ q7 q1845 q1846)
                                       have q1848 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 28799999997568, 0⟩) (⟨0, 28799999997568, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q731) rfl
                                       have q1849 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 28799999997568, 0⟩) (⟨14399999998784, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q925) rfl
                                       have q1850 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1848 q1849 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q1851 := RankCircuits.Cash.Proof.leaf ⟨14399999998784, 0, 0⟩ q925
                                       let q1852 := RankCircuits.Cash.Proof.leaf ⟨0, 28799999997568, 0⟩ q731
                                       let q1853 := RankCircuits.Cash.Proof.node q1851 q1845
                                       have q1854 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1851 q1845) (@RankCircuits.Cash.Proof.aj ℝ q7 q1852 q1853)
                                       have q1855 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1852 q1853) q1846
                                       have q1856 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1854 q1855
                                       have q1857 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q936 q1850) (RankCircuits.Cash.Proof.heqMul _ _ _ q1842 q1847) q1856
                                       let q1858 := RankCircuits.Cash.Proof.node q1809 q1852
                                       have q1859 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1809 q1852) (@RankCircuits.Cash.Proof.aj ℝ q7 q1764 q1858)
                                       let q1860 := RankCircuits.Cash.Proof.node q1823 q1853
                                       have q1861 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1823 q1853) (@RankCircuits.Cash.Proof.aj ℝ q7 q1860 q1795)
                                       let q1862 := RankCircuits.Cash.Proof.node q1764 q1858
                                       let q1863 := RankCircuits.Cash.Proof.node q1860 q1795
                                       have q1864 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1859 q1861 (@RankCircuits.Cash.Proof.aj ℝ q7 q1862 q1863)
                                       let q1865 := RankCircuits.Cash.Proof.node q1789 q1846
                                       have q1866 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1789 q1846) (@RankCircuits.Cash.Proof.aj ℝ q7 q1827 q1865)
                                       let q1867 := RankCircuits.Cash.Proof.node q1827 q1865
                                       have q1868 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1866 (@RankCircuits.Cash.Proof.aj ℝ q7 q1867 q1830)
                                       have q1869 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1862 q1863) (RankCircuits.Cash.Proof.node q1867 q1830)
                                       have q1870 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1864 q1868 q1869
                                       have q1871 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1834 q1857 q1870
                                       have q1872 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q409
                                       have q1873 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q407
                                       let q1874 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q409) 1 RankCircuits.Cash.Proof.eps
                                       have q1875 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1874 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1876 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1874 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1877 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q407) 1 RankCircuits.Cash.Proof.eps
                                       let q1878 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1877
                                       have q1879 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1876 (@RankCircuits.Cash.Proof.azr ℝ q7 q1878)
                                       have q1880 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1872 q1873 q107 q1875 q1879
                                       have q1881 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1880)
                                       have q1882 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1877) (@Eq.refl Bool true)
                                       have q1883 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1874) (@Eq.refl Bool true)
                                       let q1884 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1877
                                       let q1885 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1874
                                       have q1886 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1882 q1883 (@RankCircuits.Cash.Proof.aj ℝ q7 q1884 q1885)
                                       have q1887 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1768 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1888 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1768 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1889 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1768) q1507 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1768) RankCircuits.Cash.Proof.z q1507 q1888
                                         (@RankCircuits.Cash.Proof.azl ℝ q7 q1507)
                                       have q1890 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1773 q1505 q94 q1887 q1889
                                       have q1891 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1502 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q1892 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1888 q1891 q62
                                       have q1893 := RankCircuits.Cash.L.negD _ _ 4 q1892 (RankCircuits.Cash.L.packD _ _ q1890)
                                       have q1894 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1768) rfl
                                       have q1895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1502) rfl
                                       let q1896 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1502
                                       have q1897 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1894 q1895 (@RankCircuits.Cash.Proof.aj ℝ q7 q1769 q1896)
                                       have q1898 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q1897 q1893
                                       have q1899 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1769 q1896) RankCircuits.Cash.Proof.Kind.eq q1898
                                       have q1900 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1768) rfl
                                       have q1901 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨128, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1502) rfl
                                       let q1902 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q1768
                                       let q1903 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1502
                                       have q1904 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1900 q1901 (@RankCircuits.Cash.Proof.aj ℝ q7 q1902 q1903)
                                       have q1905 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 449999999962, 0⟩) (⟨0, 449999999962, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q377) rfl
                                       have q1906 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 449999999962, 0⟩) (⟨449999999962, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       let q1907 := RankCircuits.Cash.Proof.leaf ⟨0, 449999999962, 0⟩ q377
                                       let q1908 := RankCircuits.Cash.Proof.leaf ⟨449999999962, 0, 0⟩ q375
                                       have q1909 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1905 q1906 (@RankCircuits.Cash.Proof.aj ℝ q7 q1907 q1908)
                                       let q1910 := RankCircuits.Cash.Proof.node q1903 q1908
                                       have q1911 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1903 q1908) (@RankCircuits.Cash.Proof.aj ℝ q7 q1902 q1910)
                                       have q1912 := @RankCircuits.Cash.Proof.aj ℝ q7 q1907 (RankCircuits.Cash.Proof.node q1902 q1910)
                                       have q1913 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1911 q1912
                                       have q1914 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1899 q1904) (RankCircuits.Cash.Proof.heqMul _ _ _ q955 q1909) q1913
                                       have q1915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14399999998784, 0⟩) (⟨0, 14399999998784, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q1916 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14399999998784, 0⟩) (⟨0, 14399999998784, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q925) rfl
                                       have q1917 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 14399999998784, 0⟩) (⟨14399999998784, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q837) rfl
                                       let q1918 := RankCircuits.Cash.Proof.leaf ⟨0, 14399999998784, 0⟩ q925
                                       let q1919 := RankCircuits.Cash.Proof.leaf ⟨14399999998784, 0, 0⟩ q837
                                       have q1920 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1916 q1917 (@RankCircuits.Cash.Proof.aj ℝ q7 q1918 q1919)
                                       let q1921 := RankCircuits.Cash.Proof.leaf ⟨0, 14399999998784, 0⟩ q322
                                       have q1922 := @RankCircuits.Cash.Proof.aj ℝ q7 q1921 (RankCircuits.Cash.Proof.node q1918 q1919)
                                       have q1923 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1915 q1920 q1922
                                       have q1924 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1914 (RankCircuits.Cash.Proof.heqMul _ _ _ q974 q1923) (@RankCircuits.Cash.Proof.both ℝ _ q1907 _ q1921 _ _ _ _
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q1907 q1921) (@RankCircuits.Cash.Proof.both ℝ _ q1902 q1910 q1918 q1919 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1902 q1918)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q1910 q1919) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q1925 := RankCircuits.Cash.Proof.node q1910 q1919
                                       let q1926 := RankCircuits.Cash.Proof.node q1902 q1918
                                       let q1927 := RankCircuits.Cash.Proof.node q1884 q1925
                                       have q1928 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1884 q1925) (@RankCircuits.Cash.Proof.aj ℝ q7 q1926 q1927)
                                       let q1929 := RankCircuits.Cash.Proof.node q1921 q1907
                                       let q1930 := RankCircuits.Cash.Proof.node q1926 q1927
                                       have q1931 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1928 (@RankCircuits.Cash.Proof.aj ℝ q7 q1929 q1930)
                                       have q1932 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1929 q1930) q1885
                                       have q1933 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1931 q1932
                                       have q1934 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1881 q1886) q1924 q1933
                                       have q1935 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7199999999392, 0⟩) (⟨0, 7199999999392, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q322) rfl
                                       have q1936 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7199999999392, 0⟩) (⟨0, 7199999999392, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q840) rfl
                                       have q1937 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7199999999392, 0⟩) (⟨7199999999392, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q638) rfl
                                       let q1938 := RankCircuits.Cash.Proof.leaf ⟨0, 7199999999392, 0⟩ q840
                                       let q1939 := RankCircuits.Cash.Proof.leaf ⟨7199999999392, 0, 0⟩ q638
                                       have q1940 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1936 q1937 (@RankCircuits.Cash.Proof.aj ℝ q7 q1938 q1939)
                                       let q1941 := RankCircuits.Cash.Proof.leaf ⟨0, 7199999999392, 0⟩ q322
                                       have q1942 := @RankCircuits.Cash.Proof.aj ℝ q7 q1941 (RankCircuits.Cash.Proof.node q1938 q1939)
                                       have q1943 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1935 q1940 q1942
                                       have q1944 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q182
                                       let q1945 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q182) 1 RankCircuits.Cash.Proof.eps
                                       have q1946 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1945 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1947 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1945 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1948 := @RankCircuits.Cash.Proof.left1 ℝ _ q586 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1945) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1945) RankCircuits.Cash.Proof.z q586 q1947
                                         (@RankCircuits.Cash.Proof.azr ℝ q7 q586)
                                       have q1949 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1944 q584 q40 q1946 q1948
                                       have q1950 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1949)
                                       have q1951 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨46079999996, 0, 0⟩) (⟨46079999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q582) rfl
                                       have q1952 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨46079999996, 0, 0⟩) (⟨0, 92159999992, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1945) (@Eq.refl Bool true)
                                       let q1953 := RankCircuits.Cash.Proof.leaf ⟨46079999996, 0, 0⟩ q582
                                       let q1954 := RankCircuits.Cash.Proof.leaf ⟨0, 92159999992, 0⟩ q1945
                                       have q1955 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1951 q1952 (@RankCircuits.Cash.Proof.aj ℝ q7 q1953 q1954)
                                       let q1956 := RankCircuits.Cash.Proof.node q1939 q1953
                                       have q1957 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1939 q1953) (@RankCircuits.Cash.Proof.aj ℝ q7 q1938 q1956)
                                       let q1958 := RankCircuits.Cash.Proof.node q1938 q1956
                                       have q1959 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1957 (@RankCircuits.Cash.Proof.aj ℝ q7 q1941 q1958)
                                       have q1960 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1941 q1958) q1954
                                       have q1961 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1959 q1960
                                       have q1962 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q998 q1943) (RankCircuits.Cash.Proof.heqMul _ _ _ q1950 q1955) q1961
                                       have q1963 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1365
                                       have q1964 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q1370)
                                       let q1965 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1365) 1 RankCircuits.Cash.Proof.eps
                                       have q1966 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1965 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q1967 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1965 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q1968 := RankCircuits.Cash.Proof.pre (Real.log q1370) 1 RankCircuits.Cash.Proof.eps
                                       let q1969 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1968
                                       have q1970 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1967 (@RankCircuits.Cash.Proof.azr ℝ q7 q1969)
                                       have q1971 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1963 (RankCircuits.Cash.L.linkGiven _ _ _ q1411 q1964) q1367 q1966 q1970
                                       have q1972 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1971)
                                       have q1973 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨450, 0, 0⟩) (⟨450, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1968) (@Eq.refl Bool true)
                                       have q1974 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨450, 0, 0⟩) (⟨0, 900, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1965) (@Eq.refl Bool true)
                                       let q1975 := RankCircuits.Cash.Proof.leaf ⟨450, 0, 0⟩ q1968
                                       let q1976 := RankCircuits.Cash.Proof.leaf ⟨0, 900, 0⟩ q1965
                                       have q1977 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1973 q1974 (@RankCircuits.Cash.Proof.aj ℝ q7 q1975 q1976)
                                       let q1978 := RankCircuits.Cash.Proof.node q1956 q1975
                                       have q1979 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1956 q1975) (@RankCircuits.Cash.Proof.aj ℝ q7 q1938 q1978)
                                       let q1980 := RankCircuits.Cash.Proof.node q1938 q1978
                                       have q1981 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1979 (@RankCircuits.Cash.Proof.aj ℝ q7 q1941 q1980)
                                       have q1982 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1941 q1980) (RankCircuits.Cash.Proof.node q1976 q1954)
                                       have q1983 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1981 (@RankCircuits.Cash.Proof.ajs ℝ q7 q1954 q1976) q1982
                                       have q1984 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1962 (RankCircuits.Cash.Proof.heqMul _ _ _ q1972 q1977) q1983
                                       have q1985 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨0, 14399999998784, 0⟩) (⟨0, 7199999999392, 0⟩) (⟨0, 21599999998176, 0⟩) rfl
                                       let q1986 := RankCircuits.Cash.Proof.leaf ⟨0, 21599999998176, 0⟩ q322
                                       have q1987 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1985 (@RankCircuits.Cash.Proof.aj ℝ q7 q1986 q1907)
                                       let q1988 := RankCircuits.Cash.Proof.node q1938 q1902
                                       have q1989 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1902 q1938) (@RankCircuits.Cash.Proof.aj ℝ q7 q1988 q1918)
                                       let q1990 := RankCircuits.Cash.Proof.node q1988 q1918
                                       let q1991 := RankCircuits.Cash.Proof.node q1927 q1978
                                       have q1992 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1989 (@RankCircuits.Cash.Proof.aj ℝ q7 q1927 q1978) (@RankCircuits.Cash.Proof.aj ℝ q7 q1990 q1991)
                                       let q1993 := RankCircuits.Cash.Proof.node q1986 q1907
                                       let q1994 := RankCircuits.Cash.Proof.node q1990 q1991
                                       have q1995 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1987 q1992 (@RankCircuits.Cash.Proof.aj ℝ q7 q1993 q1994)
                                       let q1996 := RankCircuits.Cash.Proof.node q1976 q1885
                                       have q1997 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1885 q1976) (@RankCircuits.Cash.Proof.aj ℝ q7 q1996 q1954)
                                       have q1998 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1993 q1994) (RankCircuits.Cash.Proof.node q1996 q1954)
                                       have q1999 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1995 q1997 q1998
                                       have q2000 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1934 q1984 q1999
                                       have q2001 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q840 (⟨7199999999392, 0, 0⟩) (⟨0, 7199999999392, 0⟩) rfl
                                       have q2002 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1768 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                       have q2003 := @RankCircuits.Cash.Proof.both ℝ _ q1794 q1787 q1938 q1902 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2001 q2002 q62
                                       have q2004 := @RankCircuits.Cash.Proof.left1 ℝ _ q1765 q1797 q1988 RankCircuits.Cash.Proof.z q1765 q2003 (@RankCircuits.Cash.Proof.azr ℝ q7 q1765)
                                       let q2005 := RankCircuits.Cash.Proof.node q1765 q1810
                                       have q2006 := @RankCircuits.Cash.Proof.left0 ℝ _ q1802 q1810 q1988 q1765 q2005 q2004 (@RankCircuits.Cash.Proof.aj ℝ q7 q1765 q1810)
                                       let q2007 := RankCircuits.Cash.Proof.node q1822 q2005
                                       have q2008 := @RankCircuits.Cash.Proof.left1 ℝ _ q1822 q1811 q1988 q2005 q2007 q2006 (@RankCircuits.Cash.Proof.aj ℝ q7 q1822 q2005)
                                       have q2009 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q925 (⟨14399999998784, 0, 0⟩) (⟨0, 14399999998784, 0⟩) rfl
                                       have q2010 := @RankCircuits.Cash.Proof.left0 ℝ _ q1851 q1845 q1918 RankCircuits.Cash.Proof.z q1845 q2009 (@RankCircuits.Cash.Proof.azl ℝ q7 q1845)
                                       have q2011 := @RankCircuits.Cash.Proof.both ℝ _ q1823 q1853 q1988 q1918 q2007 q1845 (RankCircuits.Cash.Proof.node q2007 q1845) q2008 q2010 (@RankCircuits.Cash.Proof.aj ℝ q7 q2007 q1845)
                                       have q2012 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q837 (⟨0, 14399999998784, 0⟩) (⟨14399999998784, 0, 0⟩) rfl
                                       have q2013 := @RankCircuits.Cash.Proof.right1 ℝ _ q1910 q1919 q1795 RankCircuits.Cash.Proof.z q1910 q2012 (@RankCircuits.Cash.Proof.azr ℝ q7 q1910)
                                       let q2014 := RankCircuits.Cash.Proof.node q1884 q1910
                                       have q2015 := @RankCircuits.Cash.Proof.right1 ℝ _ q1884 q1925 q1795 q1910 q2014 q2013 (@RankCircuits.Cash.Proof.aj ℝ q7 q1884 q1910)
                                       have q2016 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2015 (@RankCircuits.Cash.Proof.aj ℝ q7 q2014 q1978)
                                       have q2017 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2011 q2016 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2018 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q322 (⟨0, 115199999990272, 0⟩) (⟨0, 21599999998176, 0⟩) (⟨0, 136799999988448, 0⟩) rfl
                                       let q2019 := RankCircuits.Cash.Proof.leaf ⟨0, 136799999988448, 0⟩ q322
                                       let q2020 := RankCircuits.Cash.Proof.node q1907 q1852
                                       have q2021 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2018 (@RankCircuits.Cash.Proof.ajs ℝ q7 q1852 q1907) (@RankCircuits.Cash.Proof.aj ℝ q7 q2019 q2020)
                                       let q2022 := RankCircuits.Cash.Proof.node q2019 q2020
                                       have q2023 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2021 (@RankCircuits.Cash.Proof.aj ℝ q7 q1764 q2022)
                                       have q2024 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1764 q2022) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2007 q1845)
                                         (RankCircuits.Cash.Proof.node q2014 q1978))
                                       have q2025 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2023 q2017 q2024
                                       let q2026 := RankCircuits.Cash.Proof.node q828 q1976
                                       have q2027 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q828 q1976) (@RankCircuits.Cash.Proof.aj ℝ q7 q2026 q1788)
                                       let q2028 := RankCircuits.Cash.Proof.node q2026 q1788
                                       have q2029 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2027 (@RankCircuits.Cash.Proof.aj ℝ q7 q2028 q1885)
                                       let q2030 := RankCircuits.Cash.Proof.node q2028 q1885
                                       have q2031 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2029 (@RankCircuits.Cash.Proof.aj ℝ q7 q2030 q1865)
                                       have q2032 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2030 q1865) (RankCircuits.Cash.Proof.node q1954 q1830)
                                       have q2033 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2031 (@RankCircuits.Cash.Proof.ajs ℝ q7 q1830 q1954) q2032
                                       have q2034 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2025 q2033 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2035 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1871 q2000 q2034
                                       have q2036 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1500 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                       have q2037 := @RankCircuits.Cash.Proof.left1 ℝ _ q1481 q1520 q1764 RankCircuits.Cash.Proof.z q1481 q2036 (@RankCircuits.Cash.Proof.azr ℝ q7 q1481)
                                       let q2038 := RankCircuits.Cash.Proof.node q1481 q1552
                                       have q2039 := @RankCircuits.Cash.Proof.left0 ℝ _ q1684 q1552 q1764 q1481 q2038 q2037 (@RankCircuits.Cash.Proof.aj ℝ q7 q1481 q1552)
                                       have q2040 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2039 (@RankCircuits.Cash.Proof.aj ℝ q7 q1690 q2038)
                                       have q2041 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q322 (⟨136799999988448, 0, 0⟩) (⟨0, 136799999988448, 0⟩) rfl
                                       have q2042 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q377 (⟨449999999962, 0, 0⟩) (⟨0, 449999999962, 0⟩) rfl
                                       have q2043 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q731 (⟨28799999997568, 0, 0⟩) (⟨0, 28799999997568, 0⟩) rfl
                                       have q2044 := @RankCircuits.Cash.Proof.left0 ℝ _ q1605 q1625 q1852 RankCircuits.Cash.Proof.z q1625 q2043 (@RankCircuits.Cash.Proof.azl ℝ q7 q1625)
                                       have q2045 := @RankCircuits.Cash.Proof.both ℝ _ q1631 q1634 q1907 q1852 RankCircuits.Cash.Proof.z q1625 q1625 q2042 q2044 (@RankCircuits.Cash.Proof.azl ℝ q7 q1625)
                                       have q2046 := @RankCircuits.Cash.Proof.both ℝ _ q1694 q1635 q2019 q2020 RankCircuits.Cash.Proof.z q1625 q1625 q2041 q2045 (@RankCircuits.Cash.Proof.azl ℝ q7 q1625)
                                       have q2047 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2040 q2046 (@RankCircuits.Cash.Proof.aj ℝ _ _ q1625)
                                       have q2048 := @RankCircuits.Cash.Proof.aj ℝ q7 q1704 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1690 q2038) q1625)
                                       have q2049 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2047 q2048
                                       have q2050 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q498 (⟨0, 57599999995136, 0⟩) (⟨57599999995136, 0, 0⟩) rfl
                                       have q2051 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2050 (@RankCircuits.Cash.Proof.azr ℝ q7 q1765)
                                       have q2052 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1537 (⟨0, 57600, 0⟩) (⟨57600, 0, 0⟩) rfl
                                       have q2053 := @RankCircuits.Cash.Proof.right0 ℝ _ q1726 q1741 q1553 RankCircuits.Cash.Proof.z q1741 q2052 (@RankCircuits.Cash.Proof.azl ℝ q7 q1741)
                                       let q2054 := RankCircuits.Cash.Proof.node q1741 q451
                                       have q2055 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q1726 q1741) q451 q1553 q1741 q2054 q2053 (@RankCircuits.Cash.Proof.aj ℝ q7 q1741 q451)
                                       have q2056 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2055 q2051 (@RankCircuits.Cash.Proof.aj ℝ q7 q2054 q1765)
                                       have q2057 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1312 (⟨0, 230400, 0⟩) (⟨230400, 0, 0⟩) rfl
                                       have q2058 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.node q2054 q1765)
                                       have q2059 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2056 q2057 q2058
                                       have q2060 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q638 (⟨0, 7199999999392, 0⟩) (⟨7199999999392, 0, 0⟩) rfl
                                       have q2061 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q582 (⟨0, 46079999996, 0⟩) (⟨46079999996, 0, 0⟩) rfl
                                       have q2062 := @RankCircuits.Cash.Proof.both ℝ _ q1561 q1289 q1939 q1953 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2060 q2061 q62
                                       have q2063 := @RankCircuits.Cash.Proof.right0 ℝ _ q1956 q1975 q1590 RankCircuits.Cash.Proof.z q1975 q2062 (@RankCircuits.Cash.Proof.azl ℝ q7 q1975)
                                       have q2064 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1502 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                       have q2065 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q375 (⟨0, 46079999996, 0⟩) (⟨449999999962, 0, 0⟩) (⟨403919999966, 0, 0⟩) rfl
                                       have q2066 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2064 q2065 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                       let q2067 := RankCircuits.Cash.Proof.leaf ⟨403919999966, 0, 0⟩ q375
                                       have q2068 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2066 (@RankCircuits.Cash.Proof.aj ℝ q7 q1884 q2067)
                                       have q2069 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1884 q2067) q1975
                                       have q2070 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2068 q2063 q2069
                                       have q2071 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2059 q2070 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2072 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2049 q2071 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2073 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1432 (⟨64, 0, 0⟩) (⟨128, 0, 0⟩) (⟨192, 0, 0⟩) rfl
                                       let q2074 := RankCircuits.Cash.Proof.leaf ⟨192, 0, 0⟩ q1432
                                       have q2075 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2073 (@RankCircuits.Cash.Proof.aj ℝ q7 q2026 q2074)
                                       let q2076 := RankCircuits.Cash.Proof.node q2026 q2074
                                       have q2077 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2075 (@RankCircuits.Cash.Proof.aj ℝ q7 q2076 q1885)
                                       let q2078 := RankCircuits.Cash.Proof.node q1846 q1226
                                       have q2079 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1226 q1846) (@RankCircuits.Cash.Proof.aj ℝ q7 q2078 q1632)
                                       let q2080 := RankCircuits.Cash.Proof.node q1207 q1789
                                       let q2081 := RankCircuits.Cash.Proof.node q2078 q1632
                                       have q2082 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1207 q1789) q2079 (@RankCircuits.Cash.Proof.aj ℝ q7 q2080 q2081)
                                       have q2083 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2076 q1885) (RankCircuits.Cash.Proof.node q2080 q2081)
                                       have q2084 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2077 q2082 q2083
                                       let q2085 := RankCircuits.Cash.Proof.node q1727 q1606
                                       have q2086 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1606 q1727) (@RankCircuits.Cash.Proof.aj ℝ q7 q1149 q2085)
                                       let q2087 := RankCircuits.Cash.Proof.node q1149 q2085
                                       have q2088 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2086 (@RankCircuits.Cash.Proof.aj ℝ q7 q1742 q2087)
                                       have q2089 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q1954 q1663) (RankCircuits.Cash.Proof.node q1742 q2087)
                                       have q2090 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q1663 q1954) q2088 q2089
                                       have q2091 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2084 q2090 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2092 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2072 q2091 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2093 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1716 q2035 q2092
                                       have q2094 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11519999999, 0, 0⟩) (⟨11519999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q820) rfl
                                       have q2095 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨11519999999, 0, 0⟩) (⟨0, 23039999998, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1064) (@Eq.refl Bool true)
                                       let q2096 := RankCircuits.Cash.Proof.leaf ⟨11519999999, 0, 0⟩ q820
                                       let q2097 := RankCircuits.Cash.Proof.leaf ⟨0, 23039999998, 0⟩ q1064
                                       have q2098 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2094 q2095 (@RankCircuits.Cash.Proof.aj ℝ q7 q2096 q2097)
                                       have q2099 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1267 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2100 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1267 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2101 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1965)
                                       have q2102 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2100 q2101
                                       have q2103 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1262 q1963 q1362 q2099 q2102
                                       have q2104 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1965 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2105 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1267) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1965) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1267)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1965) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2100 q2104 q62
                                       have q2106 := RankCircuits.Cash.L.negD _ _ 4 q2105 (RankCircuits.Cash.L.packD _ _ q2103)
                                       have q2107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1267) rfl
                                       have q2108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1965) rfl
                                       let q2109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1965
                                       have q2110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2107 q2108 (@RankCircuits.Cash.Proof.aj ℝ q7 q1268 q2109)
                                       have q2111 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2110 q2106
                                       have q2112 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1268 q2109) RankCircuits.Cash.Proof.Kind.eq q2111
                                       have q2113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1800, 0⟩) (⟨0, 1800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1267) rfl
                                       have q2114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1800, 0⟩) (⟨900, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1965) rfl
                                       let q2115 := RankCircuits.Cash.Proof.leaf ⟨0, 1800, 0⟩ q1267
                                       let q2116 := RankCircuits.Cash.Proof.leaf ⟨900, 0, 0⟩ q1965
                                       have q2117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2113 q2114 (@RankCircuits.Cash.Proof.aj ℝ q7 q2115 q2116)
                                       have q2118 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1070 q2098) (RankCircuits.Cash.Proof.heqMul _ _ _ q2112 q2117)
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q2115 q2116 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q2096 q2097 q2116 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2096 q2116)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q2097)) (@RankCircuits.Cash.Proof.aj ℝ _ q2115 _))
                                       have q2120 := @RankCircuits.Cash.Proof.ajs ℝ q7 q2115 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       let q2121 := RankCircuits.Cash.Proof.node q2096 q2116
                                       let q2122 := RankCircuits.Cash.Proof.node q2121 q1072
                                       let q2123 := RankCircuits.Cash.Proof.node q2097 q457
                                       have q2124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2121 q1072) (@RankCircuits.Cash.Proof.aj ℝ q7 q2097 q457) (@RankCircuits.Cash.Proof.aj ℝ q7 q2122 q2123)
                                       have q2125 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2115) (RankCircuits.Cash.Proof.node q2122 q2123)
                                       have q2126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2120 q2124 q2125
                                       let q2128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 6 RankCircuits.Cash.Proof.eps)
                                       have q2129 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2128
                                       let q2130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 12 RankCircuits.Cash.Proof.eps)
                                       have q2131 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2130
                                       let q2132 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2128) 1 RankCircuits.Cash.Proof.eps
                                       have q2133 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2132 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2134 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2132 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2135 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2130) 1 RankCircuits.Cash.Proof.eps
                                       let q2136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2135
                                       have q2137 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2134 (@RankCircuits.Cash.Proof.azr ℝ q7 q2136)
                                       have q2138 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2129 q2131 q1389 q2133 q2137
                                       have q2139 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2138)
                                       have q2140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3686400, 0, 0⟩) (⟨3686400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2135) (@Eq.refl Bool true)
                                       have q2141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3686400, 0, 0⟩) (⟨0, 7372800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2132) (@Eq.refl Bool true)
                                       let q2142 := RankCircuits.Cash.Proof.leaf ⟨3686400, 0, 0⟩ q2135
                                       let q2143 := RankCircuits.Cash.Proof.leaf ⟨0, 7372800, 0⟩ q2132
                                       have q2144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2140 q2141 (@RankCircuits.Cash.Proof.aj ℝ q7 q2142 q2143)
                                       have q2145 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1344
                                       have q2146 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1535 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2147 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1535 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2148 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1344) 1 RankCircuits.Cash.Proof.eps
                                       let q2149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2148
                                       have q2150 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2147 (@RankCircuits.Cash.Proof.azl ℝ q7 q2149)
                                       have q2151 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1540 q2145 q1342 q2146 q2150
                                       have q2152 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2148 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2153 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2147 q2152 q62
                                       have q2154 := RankCircuits.Cash.L.negD _ _ 4 q2153 (RankCircuits.Cash.L.packD _ _ q2151)
                                       have q2155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1535) rfl
                                       have q2156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2148) rfl
                                       let q2157 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2148
                                       have q2158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2155 q2156 (@RankCircuits.Cash.Proof.aj ℝ q7 q1536 q2157)
                                       have q2159 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2158 q2154
                                       have q2160 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1536 q2157) RankCircuits.Cash.Proof.Kind.eq q2159
                                       have q2161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 57600, 0⟩) (⟨0, 57600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1535) rfl
                                       have q2162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 57600, 0⟩) (⟨28800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2148) rfl
                                       let q2163 := RankCircuits.Cash.Proof.leaf ⟨0, 57600, 0⟩ q1535
                                       let q2164 := RankCircuits.Cash.Proof.leaf ⟨28800, 0, 0⟩ q2148
                                       have q2165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2161 q2162 (@RankCircuits.Cash.Proof.aj ℝ q7 q2163 q2164)
                                       have q2166 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2139 q2144) (RankCircuits.Cash.Proof.heqMul _ _ _ q2160 q2165)
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q2163 q2164 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q2142 q2143 q2164 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2142 q2164)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q2143)) (@RankCircuits.Cash.Proof.aj ℝ _ q2163 _))
                                       have q2169 := fun (q2167 : RankCircuits.Cash.L.D q1436 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1427 (RankCircuits.Cash.L.linkGiven _ _ _ q1412 q1413) q1429 q1434 1 _ 6 _
                                         (RankCircuits.Cash.L.packD _ _ q424) (@RankCircuits.Cash.L.topD ℝ q7 q1381) q1425 q2167 rfl
                                       have q2170 := RankCircuits.Cash.L.negD _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q1433 q1435 q1503 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1432 _ _ (@Eq.refl Bool true)) q1431 q62)
                                         (RankCircuits.Cash.L.refute _ _ q2169)
                                       let q2171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1430
                                       have q2172 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1503 q2171) RankCircuits.Cash.Proof.Kind.ge q2170
                                       have q2173 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨450, 0, 0⟩) rfl
                                       have q2174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨450, 0, 0⟩) (⟨0, 450, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1432) rfl
                                       have q2175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨450, 0, 0⟩) (⟨450, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1430) rfl
                                       have q2176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2174 q2175 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2177 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q2172 q2173 q2176
                                       have q2178 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2166 q2177 (@RankCircuits.Cash.Proof.left1 ℝ _ q2163 _ _ _ _
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ q2143 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q2143 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q2163 _))
                                       let q2179 := RankCircuits.Cash.Proof.node q2115 q2163
                                       have q2180 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2179
                                       have q2181 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2115 q2163) q2180
                                       let q2182 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2142 q2164) (RankCircuits.Cash.Proof.leaf ⟨0, 450, 0⟩ q1432)
                                       let q2183 := RankCircuits.Cash.Proof.node q2122 q2182
                                       have q2184 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2122 q2182) (@RankCircuits.Cash.Proof.aj ℝ q7 q2183 q2123)
                                       let q2185 := RankCircuits.Cash.Proof.node q2183 q2123
                                       let q2186 := RankCircuits.Cash.Proof.leaf ⟨450, 0, 0⟩ q1430
                                       let q2187 := RankCircuits.Cash.Proof.node q2143 q2186
                                       have q2188 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2184 (@RankCircuits.Cash.Proof.aj ℝ q7 q2185 q2187)
                                       let q2189 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2179
                                       have q2190 := @RankCircuits.Cash.Proof.aj ℝ q7 q2189 (RankCircuits.Cash.Proof.node q2185 q2187)
                                       have q2191 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2181 q2188 q2190
                                       have q2193 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1734 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2194 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1734 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2195 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1874)
                                       have q2196 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2194 q2195
                                       have q2197 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1730 q1872 q104 q2193 q2196
                                       have q2198 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1874 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2199 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1734) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1874) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1734)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1874) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2194 q2198 q62
                                       have q2200 := RankCircuits.Cash.L.negD _ _ 4 q2199 (RankCircuits.Cash.L.packD _ _ q2197)
                                       have q2201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1734) rfl
                                       have q2202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1874) rfl
                                       let q2203 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1874
                                       have q2204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2201 q2202 (@RankCircuits.Cash.Proof.aj ℝ q7 q1735 q2203)
                                       have q2205 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2204 q2200
                                       have q2206 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1735 q2203) RankCircuits.Cash.Proof.Kind.eq q2205
                                       have q2207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1734) rfl
                                       have q2208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1874) rfl
                                       let q2209 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1734
                                       let q2210 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1874
                                       have q2211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2207 q2208 (@RankCircuits.Cash.Proof.aj ℝ q7 q2209 q2210)
                                       let q2213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 625 RankCircuits.Cash.Proof.eps)
                                       let q2214 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2213) 1 RankCircuits.Cash.Proof.eps
                                       let q2215 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 624 RankCircuits.Cash.Proof.eps)
                                       let q2216 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2215) 1 RankCircuits.Cash.Proof.eps
                                       let q2217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2216
                                       let q2218 := RankCircuits.Cash.Proof.node q587 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2214) q2217)
                                       have q2219 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2215
                                       have q2220 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2213
                                       have q2221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 624 1 q28) rfl
                                       have q2222 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q2223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2214
                                       have q2224 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2222 (@RankCircuits.Cash.Proof.azr ℝ q7 q2223)
                                       have q2225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q376 q2224 (@RankCircuits.Cash.Proof.azl ℝ q7 q2223)
                                       have q2226 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2219 q191 q2220 q2221 (@RankCircuits.Cash.Proof.ajs ℝ q7 q2217 q587) q2225
                                       have q2229 := RankCircuits.Cash.Proof.preB q3 _ _ _ 312 312 q28
                                       have q2230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2229 rfl
                                       have q2233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 78 78 q28) rfl
                                       let q2235 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 78 RankCircuits.Cash.Proof.eps)
                                       have q2236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 39 39 q28) rfl
                                       let q2238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 39 RankCircuits.Cash.Proof.eps)
                                       have q2239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 38 1 q28) rfl
                                       have q2241 := fun (q2237 : RankCircuits.Cash.L.D q2238 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2239 _ _ _ (RankCircuits.Cash.L.refute _ _ q397) (RankCircuits.Cash.L.refute _ _ q383) q2237 rfl
                                       have q2243 := fun (q2234 : RankCircuits.Cash.L.D q2235 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2236 _ _ _ (RankCircuits.Cash.L.refute _ _ q2241)
                                         (RankCircuits.Cash.L.refute _ _ q2241) q2234 rfl
                                       have q2245 := fun (q2232 : RankCircuits.Cash.L.D q1134 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2233 _ _ _ (RankCircuits.Cash.L.refute _ _ q2243)
                                         (RankCircuits.Cash.L.refute _ _ q2243) q2232 rfl
                                       have q2247 := fun (q2231 : RankCircuits.Cash.L.D q1136 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1133 _ _ _ (RankCircuits.Cash.L.refute _ _ q2245)
                                         (RankCircuits.Cash.L.refute _ _ q2245) q2231 rfl
                                       have q2249 := fun (q2228 : RankCircuits.Cash.L.D q2215 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2230 _ _ _ (RankCircuits.Cash.L.refute _ _ q2247)
                                         (RankCircuits.Cash.L.refute _ _ q2247) q2228 rfl
                                       have q2251 := fun (q2227 : RankCircuits.Cash.L.D q2213 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2221 _ _ _ (RankCircuits.Cash.L.refute _ _ q2249)
                                         (RankCircuits.Cash.L.refute _ _ q383) q2227 rfl
                                       have q2252 := @RankCircuits.Cash.L.weaken ℝ _ q2213 1 3 rfl (RankCircuits.Cash.L.refute _ _ q2251)
                                       have q2253 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q375 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2254 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2255 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2216 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2256 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2254 q2255 q62
                                       have q2257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2253 q2256 q62
                                       have q2259 := fun (q2212 : RankCircuits.Cash.L.D q2218 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2226 q2252 (RankCircuits.Cash.L.negD _ _ _ q2257 q2212)
                                       have q2260 := @RankCircuits.Cash.L.unpackD ℝ q7 q2218 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2259)
                                       have q2261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 720000000, 0⟩) (⟨0, 720000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q2262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 720000000, 0⟩) (⟨720000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2214) rfl
                                       have q2263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 720000000, 0⟩) (⟨0, 720000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2216) rfl
                                       have q2264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2262 q2263 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q2265 := RankCircuits.Cash.Proof.leaf ⟨0, 720000000, 0⟩ q375
                                       let q2266 := RankCircuits.Cash.Proof.leaf ⟨720000000, 0, 0⟩ q2214
                                       let q2267 := RankCircuits.Cash.Proof.leaf ⟨0, 720000000, 0⟩ q2216
                                       have q2268 := @RankCircuits.Cash.Proof.aj ℝ q7 q2265 (RankCircuits.Cash.Proof.node q2266 q2267)
                                       have q2269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2261 q2264 q2268
                                       have q2270 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2206 q2211) (RankCircuits.Cash.Proof.heqMul _ _ _ q2260 q2269)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q2209 q2210 q2265 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2209 q2265) (@RankCircuits.Cash.Proof.right0 ℝ _ q2266 q2267 q2210 _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q2210 q2266) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2267)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q2271 := RankCircuits.Cash.Proof.node q2209 q2265
                                       let q2272 := RankCircuits.Cash.Proof.node q2210 q2266
                                       let q2273 := RankCircuits.Cash.Proof.node q2183 q2272
                                       have q2274 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2183 q2272) (@RankCircuits.Cash.Proof.aj ℝ q7 q2273 q2123)
                                       let q2275 := RankCircuits.Cash.Proof.node q2267 q2186
                                       have q2276 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2186 q2267) (@RankCircuits.Cash.Proof.aj ℝ q7 q2143 q2275)
                                       let q2277 := RankCircuits.Cash.Proof.node q2273 q2123
                                       let q2278 := RankCircuits.Cash.Proof.node q2143 q2275
                                       have q2279 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2274 q2276 (@RankCircuits.Cash.Proof.aj ℝ q7 q2277 q2278)
                                       have q2280 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2189 q2271) (RankCircuits.Cash.Proof.node q2277 q2278)
                                       have q2281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2189 q2271) q2279 q2280
                                       let q2283 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 24 RankCircuits.Cash.Proof.eps)
                                       have q2284 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2283
                                       let q2285 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2283) 1 RankCircuits.Cash.Proof.eps
                                       have q2286 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2285 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2287 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2285 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2288 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1196)
                                       have q2289 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2287 q2288
                                       have q2290 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2284 q1192 q1393 q2286 q2289
                                       have q2291 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2290)
                                       have q2292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨921600, 0, 0⟩) (⟨921600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1196) rfl
                                       have q2293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨921600, 0, 0⟩) (⟨0, 1843200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2285) (@Eq.refl Bool true)
                                       let q2294 := RankCircuits.Cash.Proof.leaf ⟨921600, 0, 0⟩ q1196
                                       let q2295 := RankCircuits.Cash.Proof.leaf ⟨0, 1843200, 0⟩ q2285
                                       have q2296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2292 q2293 (@RankCircuits.Cash.Proof.aj ℝ q7 q2294 q2295)
                                       have q2297 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1432 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2298 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1432 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2299 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1432
                                       have q2300 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1432) q1774 q2299 RankCircuits.Cash.Proof.z q1774 q2298 (@RankCircuits.Cash.Proof.azl ℝ q7 q1774)
                                       have q2301 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1427 q1772 q91 q2297 q2300
                                       have q2302 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1770 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2303 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2298 q2302 q62
                                       have q2304 := RankCircuits.Cash.L.negD _ _ 4 q2303 (RankCircuits.Cash.L.packD _ _ q2301)
                                       have q2305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1432) rfl
                                       have q2306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1770) rfl
                                       have q2307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2305 q2306 (@RankCircuits.Cash.Proof.aj ℝ _ q1433 _)
                                       have q2308 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2307 q2304
                                       have q2309 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1433 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1770)) RankCircuits.Cash.Proof.Kind.eq q2308
                                       have q2310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1432) rfl
                                       have q2311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨256, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1770) rfl
                                       have q2312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2310 q2311 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2313 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2291 q2296) (RankCircuits.Cash.Proof.heqMul _ _ _ q2309 q2312)
                                         (@RankCircuits.Cash.Proof.left0 ℝ _ q2294 q2295 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q2294 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2294 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q2295))
                                       let q2315 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q176) 1 RankCircuits.Cash.Proof.eps
                                       let q2316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2315
                                       let q2317 := RankCircuits.Cash.Proof.node q587 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1064) q2316)
                                       have q2318 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q176
                                       have q2319 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2315 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q2320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1064
                                       have q2321 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2319 (@RankCircuits.Cash.Proof.azr ℝ q7 q2320)
                                       have q2322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q376 q2321 (@RankCircuits.Cash.Proof.azl ℝ q7 q2320)
                                       have q2323 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2318 q191 q1063 q153 (@RankCircuits.Cash.Proof.ajs ℝ q7 q2316 q587) q2322
                                       have q2324 := @RankCircuits.Cash.L.weaken ℝ _ q174 1 3 rfl (RankCircuits.Cash.L.refute _ _ q395)
                                       have q2325 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1064 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2326 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2315 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2327 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1064) q2316 q2320 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q2315) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2325 q2326 q62
                                       have q2328 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2253 q2327 q62
                                       have q2330 := fun (q2314 : RankCircuits.Cash.L.D q2317 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2323 q2324 (RankCircuits.Cash.L.negD _ _ _ q2328 q2314)
                                       have q2331 := @RankCircuits.Cash.L.unpackD ℝ q7 q2317 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2330)
                                       have q2332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 23039999998, 0⟩) (⟨0, 23039999998, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q2333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 23039999998, 0⟩) (⟨23039999998, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1064) rfl
                                       have q2334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 23039999998, 0⟩) (⟨0, 23039999998, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2315) rfl
                                       let q2335 := RankCircuits.Cash.Proof.leaf ⟨23039999998, 0, 0⟩ q1064
                                       let q2336 := RankCircuits.Cash.Proof.leaf ⟨0, 23039999998, 0⟩ q2315
                                       have q2337 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2333 q2334 (@RankCircuits.Cash.Proof.aj ℝ q7 q2335 q2336)
                                       let q2338 := RankCircuits.Cash.Proof.leaf ⟨0, 23039999998, 0⟩ q375
                                       have q2339 := @RankCircuits.Cash.Proof.aj ℝ q7 q2338 (RankCircuits.Cash.Proof.node q2335 q2336)
                                       have q2340 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2332 q2337 q2339
                                       let q2341 := RankCircuits.Cash.Proof.node q2294 (RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q1770)
                                       let q2342 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q1432
                                       let q2343 := RankCircuits.Cash.Proof.node q2341 q2335
                                       have q2344 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2341 q2335) (@RankCircuits.Cash.Proof.aj ℝ q7 q2342 q2343)
                                       let q2345 := RankCircuits.Cash.Proof.node q2342 q2343
                                       let q2346 := RankCircuits.Cash.Proof.node q2336 q2295
                                       have q2347 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2344 (@RankCircuits.Cash.Proof.ajs ℝ q7 q2295 q2336) (@RankCircuits.Cash.Proof.aj ℝ q7 q2345 q2346)
                                       have q2348 := @RankCircuits.Cash.Proof.aj ℝ q7 q2338 (RankCircuits.Cash.Proof.node q2345 q2346)
                                       have q2349 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2347 q2348
                                       have q2350 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2313 (RankCircuits.Cash.Proof.heqMul _ _ _ q2331 q2340) q2349
                                       let q2352 := RankCircuits.Cash.Proof.node q1200 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1837) q1322)
                                       have q2353 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q2354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1837
                                       have q2355 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1323 (@RankCircuits.Cash.Proof.azr ℝ q7 q2354)
                                       have q2356 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2353 q2355 (@RankCircuits.Cash.Proof.azl ℝ q7 q2354)
                                       have q2357 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1194 q1318 q1836 q1396 (@RankCircuits.Cash.Proof.aj ℝ q7 q1200 q1322) q2356
                                       have q2361 := fun (q2359 : RankCircuits.Cash.L.D q1311 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1320 _ _ _ q2359 (@RankCircuits.Cash.L.topD ℝ q7 q1313)
                                         (RankCircuits.Cash.L.refute _ _ q1474) rfl
                                       have q2362 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1398)
                                       have q2363 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q2361) q2362
                                       have q2365 := fun (q2358 : RankCircuits.Cash.L.D q1835 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1398 _ _ _ q2358 (@RankCircuits.Cash.L.topD ℝ q7 q1835) q2363 rfl
                                       have q2366 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1199 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2367 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1837 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2368 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1314 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2369 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q1837) q1322 q2354 q1315 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2367 q2368 q62
                                       have q2370 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2366 q2369 q62
                                       have q2372 := fun (q2351 : RankCircuits.Cash.L.D q2352 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2357 (RankCircuits.Cash.L.refute _ _ q2365) (RankCircuits.Cash.L.negD _ _ _ q2370 q2351)
                                       have q2373 := @RankCircuits.Cash.L.unpackD ℝ q7 q2352 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2372)
                                       have q2374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 460800, 0⟩) (⟨0, 460800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1199) rfl
                                       have q2375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 460800, 0⟩) (⟨460800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1837) rfl
                                       have q2376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 460800, 0⟩) (⟨0, 460800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1314) rfl
                                       let q2377 := RankCircuits.Cash.Proof.leaf ⟨460800, 0, 0⟩ q1837
                                       let q2378 := RankCircuits.Cash.Proof.leaf ⟨0, 460800, 0⟩ q1314
                                       have q2379 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2375 q2376 (@RankCircuits.Cash.Proof.aj ℝ q7 q2377 q2378)
                                       let q2380 := RankCircuits.Cash.Proof.leaf ⟨0, 460800, 0⟩ q1199
                                       have q2381 := @RankCircuits.Cash.Proof.aj ℝ q7 q2380 (RankCircuits.Cash.Proof.node q2377 q2378)
                                       have q2382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2374 q2379 q2381
                                       have q2383 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1353
                                       let q2384 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1353) 1 RankCircuits.Cash.Proof.eps
                                       have q2385 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2384 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2386 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2384 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2387 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1215)
                                       have q2388 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2386 q2387
                                       have q2389 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2383 q1210 q1355 q2385 q2388
                                       have q2390 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2389)
                                       have q2391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7200, 0, 0⟩) (⟨7200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1215) rfl
                                       have q2392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨7200, 0, 0⟩) (⟨0, 14400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2384) (@Eq.refl Bool true)
                                       let q2393 := RankCircuits.Cash.Proof.leaf ⟨7200, 0, 0⟩ q1215
                                       let q2394 := RankCircuits.Cash.Proof.leaf ⟨0, 14400, 0⟩ q2384
                                       have q2395 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2391 q2392 (@RankCircuits.Cash.Proof.aj ℝ q7 q2393 q2394)
                                       have q2396 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2373 q2382) (RankCircuits.Cash.Proof.heqMul _ _ _ q2390 q2395)
                                         (@RankCircuits.Cash.Proof.left1 ℝ _ q2380 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q2377 q2378 q2393 q2394 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2377 q2393)
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q2378 q2394) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q2380 _))
                                       have q2397 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q544 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2398 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q544 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2399 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q662)
                                       have q2400 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2398 q2399
                                       have q2401 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q549 q661 q198 q2397 q2400
                                       have q2402 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q662 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2403 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q544) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q662) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q544)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q662) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2398 q2402 q62
                                       have q2404 := RankCircuits.Cash.L.negD _ _ 4 q2403 (RankCircuits.Cash.L.packD _ _ q2401)
                                       have q2405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q544) rfl
                                       have q2406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q662) rfl
                                       let q2407 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q662
                                       have q2408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2405 q2406 (@RankCircuits.Cash.Proof.aj ℝ q7 q545 q2407)
                                       have q2409 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2408 q2404
                                       have q2410 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q545 q2407) RankCircuits.Cash.Proof.Kind.eq q2409
                                       have q2411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1799999999848, 0⟩) (⟨0, 1799999999848, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q544) rfl
                                       have q2412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1799999999848, 0⟩) (⟨899999999924, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q662) rfl
                                       let q2413 := RankCircuits.Cash.Proof.leaf ⟨0, 1799999999848, 0⟩ q544
                                       let q2414 := RankCircuits.Cash.Proof.leaf ⟨899999999924, 0, 0⟩ q662
                                       have q2415 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2411 q2412 (@RankCircuits.Cash.Proof.aj ℝ q7 q2413 q2414)
                                       have q2416 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2396 (RankCircuits.Cash.Proof.heqMul _ _ _ q2410 q2415) (@RankCircuits.Cash.Proof.both ℝ _ q2380 _ q2413 q2414 _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q2380 q2413) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q2414 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q2414) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q2417 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2238
                                       have q2418 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2235
                                       let q2419 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2238) 1 RankCircuits.Cash.Proof.eps
                                       have q2420 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2419 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2421 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2419 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2422 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2235) 1 RankCircuits.Cash.Proof.eps
                                       let q2423 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2422
                                       have q2424 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2421 (@RankCircuits.Cash.Proof.azr ℝ q7 q2423)
                                       have q2425 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2417 q2418 q2236 q2420 q2424
                                       have q2426 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2425)
                                       have q2427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5760000000, 0, 0⟩) (⟨5760000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2422) (@Eq.refl Bool true)
                                       have q2428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5760000000, 0, 0⟩) (⟨0, 11520000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2419) (@Eq.refl Bool true)
                                       let q2429 := RankCircuits.Cash.Proof.leaf ⟨5760000000, 0, 0⟩ q2422
                                       let q2430 := RankCircuits.Cash.Proof.leaf ⟨0, 11520000000, 0⟩ q2419
                                       have q2431 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2427 q2428 (@RankCircuits.Cash.Proof.aj ℝ q7 q2429 q2430)
                                       have q2432 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps))
                                       have q2433 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1314 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2434 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1314 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2435 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 2 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                       let q2436 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2435
                                       have q2437 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2434 (@RankCircuits.Cash.Proof.azr ℝ q7 q2436)
                                       have q2438 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1318 q2432 q1383 q2433 q2437
                                       have q2439 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2438)
                                       have q2440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14745600, 0, 0⟩) (⟨14745600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2435) (@Eq.refl Bool true)
                                       have q2441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨14745600, 0, 0⟩) (⟨0, 29491200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1314) rfl
                                       let q2442 := RankCircuits.Cash.Proof.leaf ⟨14745600, 0, 0⟩ q2435
                                       have q2443 := @RankCircuits.Cash.Proof.aj ℝ q7 q2442 (RankCircuits.Cash.Proof.leaf ⟨0, 29491200, 0⟩ q1314)
                                       have q2444 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2440 q2441 q2443
                                       have q2445 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2426 q2431) (RankCircuits.Cash.Proof.heqMul _ _ _ q2439 q2444)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q2429 q2430 q2442 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2429 q2442) (@RankCircuits.Cash.Proof.aj ℝ _ q2430 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q2446 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q2377 q2393) q2414
                                       let q2447 := RankCircuits.Cash.Proof.node q2429 q2442
                                       have q2448 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1314 (⟨0, 460800, 0⟩) (⟨0, 29491200, 0⟩) (⟨0, 29952000, 0⟩) rfl
                                       let q2449 := RankCircuits.Cash.Proof.leaf ⟨0, 29952000, 0⟩ q1314
                                       have q2450 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2448 (@RankCircuits.Cash.Proof.aj ℝ q7 q2394 q2449)
                                       let q2451 := RankCircuits.Cash.Proof.node q2394 q2449
                                       have q2452 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2450 (@RankCircuits.Cash.Proof.aj ℝ q7 q2430 q2451)
                                       let q2453 := RankCircuits.Cash.Proof.node q2446 q2447
                                       let q2454 := RankCircuits.Cash.Proof.node q2430 q2451
                                       have q2455 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2446 q2447) q2452 (@RankCircuits.Cash.Proof.aj ℝ q7 q2453 q2454)
                                       let q2456 := RankCircuits.Cash.Proof.node q2380 q2413
                                       have q2457 := @RankCircuits.Cash.Proof.aj ℝ q7 q2456 (RankCircuits.Cash.Proof.node q2453 q2454)
                                       have q2458 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2455 q2457
                                       have q2459 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2416 q2445 q2458
                                       have q2460 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q405
                                       let q2461 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q405) 1 RankCircuits.Cash.Proof.eps
                                       have q2462 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2461 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2463 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2461 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2464 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2461
                                       let q2465 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2461
                                       have q2466 := @RankCircuits.Cash.Proof.left1 ℝ _ q457 q2464 q2465 RankCircuits.Cash.Proof.z q457 q2463 (@RankCircuits.Cash.Proof.azr ℝ q7 q457)
                                       have q2467 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2460 q25 q112 q2462 q2466
                                       have q2468 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2467)
                                       have q2469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q456) (@Eq.refl Bool true)
                                       have q2470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2461) (@Eq.refl Bool true)
                                       have q2471 := @RankCircuits.Cash.Proof.mulL ℝ _ q457 q2464 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1108 q2465 (RankCircuits.Cash.Proof.node q1108 q2465) q2469 q2470
                                         (@RankCircuits.Cash.Proof.aj ℝ q7 q1108 q2465)
                                       have q2472 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q1349
                                       have q2473 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2148 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2474 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2148 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2475 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1349) 1 RankCircuits.Cash.Proof.eps
                                       let q2476 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2475
                                       have q2477 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2474 (@RankCircuits.Cash.Proof.azl ℝ q7 q2476)
                                       have q2478 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2145 q2472 q1346 q2473 q2477
                                       have q2479 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2475 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2480 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2474 q2479 q62
                                       have q2481 := RankCircuits.Cash.L.negD _ _ 4 q2480 (RankCircuits.Cash.L.packD _ _ q2478)
                                       have q2482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2148) rfl
                                       have q2483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2475) rfl
                                       have q2484 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2482 q2483 (@RankCircuits.Cash.Proof.aj ℝ _ q2149 _)
                                       have q2485 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2484 q2481
                                       have q2486 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q2149 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2475)) RankCircuits.Cash.Proof.Kind.eq q2485
                                       have q2487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 28800, 0⟩) (⟨0, 28800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2148) rfl
                                       have q2488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 28800, 0⟩) (⟨14400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2475) rfl
                                       have q2489 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2487 q2488 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2490 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2468 q2471) (RankCircuits.Cash.Proof.heqMul _ _ _ q2486 q2489)
                                         (@RankCircuits.Cash.Proof.left0 ℝ _ q1108 q2465 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q1108 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1108 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q2465))
                                       let q2491 := RankCircuits.Cash.Proof.leaf ⟨14400, 0, 0⟩ q2475
                                       let q2492 := RankCircuits.Cash.Proof.node q1108 q2491
                                       let q2493 := RankCircuits.Cash.Proof.leaf ⟨0, 28800, 0⟩ q2148
                                       let q2494 := RankCircuits.Cash.Proof.node q2453 q2492
                                       have q2495 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2453 q2492) (@RankCircuits.Cash.Proof.aj ℝ q7 q2493 q2494)
                                       let q2496 := RankCircuits.Cash.Proof.node q2493 q2494
                                       let q2497 := RankCircuits.Cash.Proof.node q2465 q2454
                                       have q2498 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2495 (@RankCircuits.Cash.Proof.ajs ℝ q7 q2454 q2465) (@RankCircuits.Cash.Proof.aj ℝ q7 q2496 q2497)
                                       have q2499 := @RankCircuits.Cash.Proof.aj ℝ q7 q2456 (RankCircuits.Cash.Proof.node q2496 q2497)
                                       have q2500 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2498 q2499
                                       have q2501 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2459 q2490 q2500
                                       let q2502 := RankCircuits.Cash.Proof.node q2493 q2342
                                       let q2503 := RankCircuits.Cash.Proof.node q2343 q2494
                                       have q2504 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2342 q2493) (@RankCircuits.Cash.Proof.aj ℝ q7 q2343 q2494) (@RankCircuits.Cash.Proof.aj ℝ q7 q2502 q2503)
                                       let q2505 := RankCircuits.Cash.Proof.node q2336 q2465
                                       have q2506 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2336 q2465) (@RankCircuits.Cash.Proof.aj ℝ q7 q2505 q2454)
                                       let q2507 := RankCircuits.Cash.Proof.node q2505 q2454
                                       have q2508 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2506 (@RankCircuits.Cash.Proof.aj ℝ q7 q2507 q2295)
                                       let q2509 := RankCircuits.Cash.Proof.node q2502 q2503
                                       let q2510 := RankCircuits.Cash.Proof.node q2507 q2295
                                       have q2511 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2504 q2508 (@RankCircuits.Cash.Proof.aj ℝ q7 q2509 q2510)
                                       have q2512 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2456 q2338) (RankCircuits.Cash.Proof.node q2509 q2510)
                                       have q2513 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2338 q2456) q2511 q2512
                                       have q2514 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2350 q2501 q2513
                                       have q2515 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2380
                                       let q2516 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2380
                                       have q2517 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2515 (@RankCircuits.Cash.Proof.aj ℝ q7 q2516 q2413)
                                       let q2518 := RankCircuits.Cash.Proof.node q2516 q2413
                                       have q2519 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2517 (@RankCircuits.Cash.Proof.aj ℝ q7 q2518 q2179)
                                       have q2520 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q375 (⟨0, 720000000, 0⟩) (⟨0, 23039999998, 0⟩) (⟨0, 23759999998, 0⟩) rfl
                                       let q2521 := RankCircuits.Cash.Proof.leaf ⟨0, 23759999998, 0⟩ q375
                                       have q2522 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2520 (@RankCircuits.Cash.Proof.aj ℝ q7 q2209 q2521)
                                       have q2523 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2518 q2179) (RankCircuits.Cash.Proof.node q2209 q2521)
                                       have q2524 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2519 q2522 q2523
                                       have q2525 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2148 (⟨28800, 0, 0⟩) (⟨0, 28800, 0⟩) rfl
                                       have q2526 := @RankCircuits.Cash.Proof.left1 ℝ _ q2142 q2164 q2493 RankCircuits.Cash.Proof.z q2142 q2525 (@RankCircuits.Cash.Proof.azr ℝ q7 q2142)
                                       have q2527 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1432 (⟨0, 450, 0⟩) (⟨256, 0, 0⟩) (⟨0, 194, 0⟩) rfl
                                       let q2528 := RankCircuits.Cash.Proof.leaf ⟨0, 194, 0⟩ q1432
                                       have q2529 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2526 q2527 (@RankCircuits.Cash.Proof.aj ℝ q7 q2142 q2528)
                                       let q2530 := RankCircuits.Cash.Proof.node q2142 q2528
                                       have q2531 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2529 (@RankCircuits.Cash.Proof.aj ℝ q7 q2122 q2530)
                                       have q2532 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2122 q2530) q2272
                                       have q2533 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2531 q2532
                                       have q2534 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1064 (⟨0, 23039999998, 0⟩) (⟨23039999998, 0, 0⟩) rfl
                                       have q2535 := @RankCircuits.Cash.Proof.right1 ℝ _ q2341 q2335 q2097 RankCircuits.Cash.Proof.z q2341 q2534 (@RankCircuits.Cash.Proof.azr ℝ q7 q2341)
                                       have q2536 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q456 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2537 := @RankCircuits.Cash.Proof.right0 ℝ _ q1108 q2491 q457 RankCircuits.Cash.Proof.z q2491 q2536 (@RankCircuits.Cash.Proof.azl ℝ q7 q2491)
                                       have q2538 := @RankCircuits.Cash.Proof.right1 ℝ _ q2453 q2492 q457 q2491 (RankCircuits.Cash.Proof.node q2453 q2491) q2537 (@RankCircuits.Cash.Proof.aj ℝ q7 q2453 q2491)
                                       have q2539 := @RankCircuits.Cash.Proof.aj ℝ q7 q2341 (RankCircuits.Cash.Proof.node q2453 q2491)
                                       have q2540 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2535 q2538 q2539
                                       have q2541 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2533 q2540 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q2542 := RankCircuits.Cash.Proof.node q2143 q2430
                                       have q2543 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2143 q2430) (@RankCircuits.Cash.Proof.aj ℝ q7 q2542 q2451)
                                       let q2544 := RankCircuits.Cash.Proof.node q2542 q2451
                                       have q2545 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2543 (@RankCircuits.Cash.Proof.aj ℝ q7 q2505 q2544)
                                       let q2546 := RankCircuits.Cash.Proof.node q2295 q2186
                                       have q2547 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2186 q2295) (@RankCircuits.Cash.Proof.aj ℝ q7 q2267 q2546)
                                       have q2548 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2505 q2544) (RankCircuits.Cash.Proof.node q2267 q2546)
                                       have q2549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2545 q2547 q2548
                                       have q2550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2541 q2549 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2524 q2550 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2553 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q580 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2554 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q580 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2555 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q580) q2316 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q580) RankCircuits.Cash.Proof.z q2316 q2554
                                         (@RankCircuits.Cash.Proof.azl ℝ q7 q2316)
                                       have q2556 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q585 q2318 q149 q2553 q2555
                                       have q2557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2554 q2326 q62
                                       have q2558 := RankCircuits.Cash.L.negD _ _ 4 q2557 (RankCircuits.Cash.L.packD _ _ q2556)
                                       have q2559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q580) rfl
                                       have q2560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2315) rfl
                                       let q2561 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2315
                                       have q2562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2559 q2560 (@RankCircuits.Cash.Proof.aj ℝ q7 q581 q2561)
                                       have q2563 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2562 q2558
                                       have q2564 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q581 q2561) RankCircuits.Cash.Proof.Kind.eq q2563
                                       have q2565 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 46079999996, 0⟩) (⟨0, 46079999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q580) rfl
                                       have q2566 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 46079999996, 0⟩) (⟨23039999998, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2315) rfl
                                       let q2567 := RankCircuits.Cash.Proof.leaf ⟨0, 46079999996, 0⟩ q580
                                       let q2568 := RankCircuits.Cash.Proof.leaf ⟨23039999998, 0, 0⟩ q2315
                                       have q2569 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2565 q2566 (@RankCircuits.Cash.Proof.aj ℝ q7 q2567 q2568)
                                       have q2570 := RankCircuits.Cash.Proof.preB q3 _ _ _ 625 625 q28
                                       have q2571 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2570 rfl
                                       have q2572 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2214 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2573 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1250 RankCircuits.Cash.Proof.eps)
                                       have q2574 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2573
                                       have q2575 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2214 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2576 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2573) 1 RankCircuits.Cash.Proof.eps
                                       let q2577 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2576
                                       have q2578 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2575 (@RankCircuits.Cash.Proof.azl ℝ q7 q2577)
                                       have q2579 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2220 q2574 q2571 q2572 q2578
                                       have q2580 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2576 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2581 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2575 q2580 q62
                                       have q2582 := RankCircuits.Cash.L.negD _ _ 4 q2581 (RankCircuits.Cash.L.packD _ _ q2579)
                                       have q2583 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2214) rfl
                                       have q2584 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2576) rfl
                                       have q2585 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2583 q2584 (@RankCircuits.Cash.Proof.aj ℝ _ q2223 _)
                                       have q2586 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2585 q2582
                                       have q2587 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q2223 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2576)) RankCircuits.Cash.Proof.Kind.eq q2586
                                       have q2588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 720000000, 0⟩) (⟨0, 720000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2214) rfl
                                       have q2589 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 720000000, 0⟩) (⟨360000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2576) rfl
                                       have q2590 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2588 q2589 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2591 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q184
                                       have q2592 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q375 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2593 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q375 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       let q2594 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q184) 1 RankCircuits.Cash.Proof.eps
                                       let q2595 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2594
                                       have q2596 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2593 (@RankCircuits.Cash.Proof.azl ℝ q7 q2595)
                                       have q2597 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q191 q2591 q185 q2592 q2596
                                       have q2598 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2594 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2593 q2598 q62
                                       have q2600 := RankCircuits.Cash.L.negD _ _ 4 q2599 (RankCircuits.Cash.L.packD _ _ q2597)
                                       have q2601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q2602 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2594) rfl
                                       have q2603 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2601 q2602 (@RankCircuits.Cash.Proof.aj ℝ _ q587 _)
                                       have q2604 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2603 q2600
                                       have q2605 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q587 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2594)) RankCircuits.Cash.Proof.Kind.eq q2604
                                       have q2606 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 368639999968, 0⟩) (⟨0, 368639999968, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q2607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 368639999968, 0⟩) (⟨184319999984, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2594) rfl
                                       have q2608 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2606 q2607 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       let q2610 := RankCircuits.Cash.Proof.node q1878 (RankCircuits.Cash.Proof.node q1433 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2461))
                                       have q2611 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1877 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2612 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2461)
                                       have q2613 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1508 q2612
                                       have q2614 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2611 q2613 q2612
                                       have q2615 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1873 q1427 q2460 q109 (@RankCircuits.Cash.Proof.aj ℝ q7 q1878 q1433) q2614
                                       have q2616 := @RankCircuits.Cash.L.weaken ℝ _ q405 1 3 rfl (RankCircuits.Cash.L.refute _ _ q444)
                                       have q2617 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1877 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2618 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1432 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2619 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2461 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2620 := @RankCircuits.Cash.Proof.both ℝ _ q1433 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2461) q1503 (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ q2461) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2618 q2619 q62
                                       have q2621 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2617 q2620 q62
                                       have q2623 := fun (q2609 : RankCircuits.Cash.L.D q2610 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2615 q2616 (RankCircuits.Cash.L.negD _ _ _ q2621 q2609)
                                       have q2624 := @RankCircuits.Cash.L.unpackD ℝ q7 q2610 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2623)
                                       have q2625 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1877) rfl
                                       have q2626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1432) rfl
                                       have q2627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2461) rfl
                                       have q2628 := @RankCircuits.Cash.Proof.mulL ℝ _ q1433 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2461) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q2299 q2464
                                         (RankCircuits.Cash.Proof.node q2299 q2464) q2626 q2627 (@RankCircuits.Cash.Proof.aj ℝ q7 q2299 q2464)
                                       let q2629 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1877
                                       have q2630 := @RankCircuits.Cash.Proof.aj ℝ q7 q2629 (RankCircuits.Cash.Proof.node q2299 q2464)
                                       have q2631 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2625 q2628 q2630
                                       have q2632 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2594 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2633 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2594 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2634 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1945)
                                       have q2635 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2633 q2634
                                       have q2636 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2591 q1944 q38 q2632 q2635
                                       have q2637 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1945 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2638 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2594) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1945) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2594)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1945) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2633 q2637 q62
                                       have q2639 := RankCircuits.Cash.L.negD _ _ 4 q2638 (RankCircuits.Cash.L.packD _ _ q2636)
                                       have q2640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2594) rfl
                                       have q2641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1945) rfl
                                       let q2642 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1945
                                       have q2643 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2640 q2641 (@RankCircuits.Cash.Proof.aj ℝ q7 q2595 q2642)
                                       have q2644 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2643 q2639
                                       have q2645 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q2595 q2642) RankCircuits.Cash.Proof.Kind.eq q2644
                                       have q2646 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 184319999984, 0⟩) (⟨0, 184319999984, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2594) rfl
                                       have q2647 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 184319999984, 0⟩) (⟨92159999992, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1945) rfl
                                       let q2648 := RankCircuits.Cash.Proof.leaf ⟨0, 184319999984, 0⟩ q2594
                                       let q2649 := RankCircuits.Cash.Proof.leaf ⟨92159999992, 0, 0⟩ q1945
                                       have q2650 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2646 q2647 (@RankCircuits.Cash.Proof.aj ℝ q7 q2648 q2649)
                                       let q2651 := RankCircuits.Cash.Proof.node q2464 q2649
                                       have q2652 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2464 q2649) (@RankCircuits.Cash.Proof.aj ℝ q7 q2648 q2651)
                                       let q2653 := RankCircuits.Cash.Proof.node q2648 q2651
                                       have q2654 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2652 (@RankCircuits.Cash.Proof.aj ℝ q7 q2299 q2653)
                                       have q2655 := @RankCircuits.Cash.Proof.aj ℝ q7 q2629 (RankCircuits.Cash.Proof.node q2299 q2653)
                                       have q2656 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2654 q2655
                                       have q2657 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2624 q2631) (RankCircuits.Cash.Proof.heqMul _ _ _ q2645 q2650) q2656
                                       let q2658 := RankCircuits.Cash.Proof.leaf ⟨0, 368639999968, 0⟩ q375
                                       have q2659 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2594 (⟨184319999984, 0, 0⟩) (⟨0, 184319999984, 0⟩) rfl
                                       have q2660 := @RankCircuits.Cash.Proof.right0 ℝ _ q2648 q2651 (RankCircuits.Cash.Proof.leaf ⟨184319999984, 0, 0⟩ q2594) RankCircuits.Cash.Proof.z q2651 q2659 (@RankCircuits.Cash.Proof.azl ℝ q7 q2651)
                                       have q2661 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2660 (@RankCircuits.Cash.Proof.aj ℝ q7 q2299 q2651)
                                       have q2662 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2629 q2658) (RankCircuits.Cash.Proof.node q2299 q2651)
                                       have q2663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2658 q2629) q2661 q2662
                                       have q2664 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2605 q2608) q2657 q2663
                                       have q2665 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2587 q2590) q2664 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ q2299 q2651 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q2299) (@RankCircuits.Cash.Proof.aj ℝ _ _ q2651) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q2666 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2564 q2569) q2665 (@RankCircuits.Cash.Proof.both ℝ _ q2567 q2568 _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q2567 _) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q2568 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2568 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q2667 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre p.L 3 RankCircuits.Cash.Proof.eps)
                                       have q2668 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2667
                                       let q2669 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2667) 1 RankCircuits.Cash.Proof.eps
                                       have q2670 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2669 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2671 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2669 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2672 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2132)
                                       have q2673 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2671 q2672
                                       have q2674 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2668 q2129 q1387 q2670 q2673
                                       have q2675 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q2674)
                                       have q2676 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7372800, 0, 0⟩) (⟨7372800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2132) rfl
                                       have q2677 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨7372800, 0, 0⟩) (⟨0, 14745600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2669) (@Eq.refl Bool true)
                                       let q2678 := RankCircuits.Cash.Proof.leaf ⟨7372800, 0, 0⟩ q2132
                                       let q2679 := RankCircuits.Cash.Proof.leaf ⟨0, 14745600, 0⟩ q2669
                                       have q2680 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2676 q2677 (@RankCircuits.Cash.Proof.aj ℝ q7 q2678 q2679)
                                       have q2681 := RankCircuits.Cash.Proof.preB q3 _ _ _ 1250 1250 q28
                                       have q2682 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2681 rfl
                                       have q2683 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2576 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2684 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2576 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2685 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1615)
                                       have q2686 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2684 q2685
                                       have q2687 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2574 q1612 q2682 q2683 q2686
                                       have q2688 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1615 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2689 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2576) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1615) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2576)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1615) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2684 q2688 q62
                                       have q2690 := RankCircuits.Cash.L.negD _ _ 4 q2689 (RankCircuits.Cash.L.packD _ _ q2687)
                                       have q2691 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2576) rfl
                                       have q2692 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1615) rfl
                                       let q2693 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1615
                                       have q2694 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2691 q2692 (@RankCircuits.Cash.Proof.aj ℝ q7 q2577 q2693)
                                       have q2695 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2694 q2690
                                       have q2696 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q2577 q2693) RankCircuits.Cash.Proof.Kind.eq q2695
                                       have q2697 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 360000000, 0⟩) (⟨0, 360000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2576) rfl
                                       have q2698 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 360000000, 0⟩) (⟨180000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1615) rfl
                                       let q2699 := RankCircuits.Cash.Proof.leaf ⟨0, 360000000, 0⟩ q2576
                                       let q2700 := RankCircuits.Cash.Proof.leaf ⟨180000000, 0, 0⟩ q1615
                                       have q2701 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2697 q2698 (@RankCircuits.Cash.Proof.aj ℝ q7 q2699 q2700)
                                       let q2703 := RankCircuits.Cash.Proof.node q587 (RankCircuits.Cash.Proof.node q828 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2419))
                                       have q2704 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ (RankCircuits.Cash.L.linkGiven _ _ _ q156 q819) q191 q2417 q2239 (@RankCircuits.Cash.Proof.ajs ℝ q7 q828 q587)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q380 _ q587 q828 _ _ _ q376 (@RankCircuits.Cash.Proof.left0 ℝ _ q824 _ q828 _ _ q827 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                       have q2705 := @RankCircuits.Cash.L.weaken ℝ _ q2238 1 3 rfl (RankCircuits.Cash.L.refute _ _ q2241)
                                       have q2706 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2419 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2707 := @RankCircuits.Cash.Proof.both ℝ _ q828 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2419) q824 (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ q2419) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q821 q2706 q62
                                       have q2708 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2253 q2707 q62
                                       have q2710 := fun (q2702 : RankCircuits.Cash.L.D q2703 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2704 q2705 (RankCircuits.Cash.L.negD _ _ _ q2708 q2702)
                                       have q2711 := @RankCircuits.Cash.L.unpackD ℝ q7 q2703 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2710)
                                       have q2712 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 11520000000, 0⟩) (⟨0, 11520000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q2713 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 11520000000, 0⟩) (⟨0, 11520000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q820) rfl
                                       have q2714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 11520000000, 0⟩) (⟨11520000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2419) rfl
                                       let q2715 := RankCircuits.Cash.Proof.leaf ⟨0, 11520000000, 0⟩ q820
                                       let q2716 := RankCircuits.Cash.Proof.leaf ⟨11520000000, 0, 0⟩ q2419
                                       have q2717 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2713 q2714 (@RankCircuits.Cash.Proof.aj ℝ q7 q2715 q2716)
                                       let q2718 := RankCircuits.Cash.Proof.leaf ⟨0, 11520000000, 0⟩ q375
                                       have q2719 := @RankCircuits.Cash.Proof.aj ℝ q7 q2718 (RankCircuits.Cash.Proof.node q2715 q2716)
                                       have q2720 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2712 q2717 q2719
                                       let q2721 := RankCircuits.Cash.Proof.node q2700 q2716
                                       have q2722 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2700 q2716) (@RankCircuits.Cash.Proof.aj ℝ q7 q2699 q2721)
                                       let q2723 := RankCircuits.Cash.Proof.node q2699 q2721
                                       have q2724 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2722 (@RankCircuits.Cash.Proof.aj ℝ q7 q2715 q2723)
                                       have q2725 := @RankCircuits.Cash.Proof.aj ℝ q7 q2718 (RankCircuits.Cash.Proof.node q2715 q2723)
                                       have q2726 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2724 q2725
                                       have q2727 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2696 q2701) (RankCircuits.Cash.Proof.heqMul _ _ _ q2711 q2720) q2726
                                       let q2728 := RankCircuits.Cash.Proof.node q2678 q2721
                                       have q2729 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2678 q2721) (@RankCircuits.Cash.Proof.aj ℝ q7 q2699 q2728)
                                       let q2730 := RankCircuits.Cash.Proof.node q2699 q2728
                                       have q2731 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2729 (@RankCircuits.Cash.Proof.aj ℝ q7 q2730 q2679)
                                       let q2732 := RankCircuits.Cash.Proof.node q2730 q2679
                                       have q2733 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2731 (@RankCircuits.Cash.Proof.aj ℝ q7 q2715 q2732)
                                       have q2734 := @RankCircuits.Cash.Proof.aj ℝ q7 q2718 (RankCircuits.Cash.Proof.node q2715 q2732)
                                       have q2735 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q2733 q2734
                                       have q2736 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2675 q2680) q2727 q2735
                                       let q2738 := RankCircuits.Cash.Proof.node q2476 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2384) q1322)
                                       have q2739 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2475 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q2740 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2384
                                       have q2741 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1323 (@RankCircuits.Cash.Proof.azr ℝ q7 q2740)
                                       have q2742 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2739 q2741 (@RankCircuits.Cash.Proof.azl ℝ q7 q2740)
                                       have q2743 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2472 q1318 q2383 q1351 (@RankCircuits.Cash.Proof.aj ℝ q7 q2476 q1322) q2742
                                       have q2744 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2384 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2745 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q2384) q1322 q2740 q1315 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2744 q2368 q62
                                       have q2746 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2479 q2745 q62
                                       have q2748 := fun (q2737 : RankCircuits.Cash.L.D q2738 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2743 (RankCircuits.Cash.L.refute _ _ q1458) (RankCircuits.Cash.L.negD _ _ _ q2746 q2737)
                                       have q2749 := @RankCircuits.Cash.L.unpackD ℝ q7 q2738 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2748)
                                       have q2750 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14400, 0⟩) (⟨0, 14400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2475) rfl
                                       have q2751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 14400, 0⟩) (⟨14400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2384) rfl
                                       have q2752 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14400, 0⟩) (⟨0, 14400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1314) rfl
                                       let q2753 := RankCircuits.Cash.Proof.leaf ⟨14400, 0, 0⟩ q2384
                                       let q2754 := RankCircuits.Cash.Proof.leaf ⟨0, 14400, 0⟩ q1314
                                       have q2755 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2751 q2752 (@RankCircuits.Cash.Proof.aj ℝ q7 q2753 q2754)
                                       let q2756 := RankCircuits.Cash.Proof.leaf ⟨0, 14400, 0⟩ q2475
                                       have q2757 := @RankCircuits.Cash.Proof.aj ℝ q7 q2756 (RankCircuits.Cash.Proof.node q2753 q2754)
                                       have q2758 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2750 q2755 q2757
                                       let q2760 := RankCircuits.Cash.Proof.pre q3 10000 RankCircuits.Cash.Proof.eps
                                       let q2761 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2760
                                       let q2762 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q2761) 1 RankCircuits.Cash.Proof.eps
                                       let q2763 := RankCircuits.Cash.Proof.node q1322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2762)
                                       have q2764 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q2761
                                       have q2765 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2766 := @RankCircuits.Cash.Proof.left1 ℝ _ q2761 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                         (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps)) q1313 RankCircuits.Cash.Proof.z q2761 q2765 (@RankCircuits.Cash.Proof.azr ℝ q7 q2761)
                                       have q2768 := RankCircuits.Cash.Proof.preB q3 _ _ _ 5000 5000 q28
                                       have q2769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q2768 rfl
                                       have q2774 := fun (q2772 : RankCircuits.Cash.L.D q2573 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2571 _ _ _ (RankCircuits.Cash.L.refute _ _ q2251)
                                         (RankCircuits.Cash.L.refute _ _ q2251) q2772 rfl
                                       have q2776 := fun (q2771 : RankCircuits.Cash.L.D q1611 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2682 _ _ _ (RankCircuits.Cash.L.refute _ _ q2774)
                                         (RankCircuits.Cash.L.refute _ _ q2774) q2771 rfl
                                       have q2778 := fun (q2770 : RankCircuits.Cash.L.D q1613 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1610 _ _ _ (RankCircuits.Cash.L.refute _ _ q2776)
                                         (RankCircuits.Cash.L.refute _ _ q2776) q2770 rfl
                                       have q2780 := fun (q2767 : RankCircuits.Cash.L.D q2761 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q2769 _ _ _ (RankCircuits.Cash.L.refute _ _ q2778)
                                         (RankCircuits.Cash.L.refute _ _ q2778) q2767 rfl
                                       have q2781 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q3 38 _ q188 q2238 q156 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q2239) q2236
                                       have q2782 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2781 q2233
                                       have q2783 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2782 q1133
                                       have q2784 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2783 q2230
                                       have q2785 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q2784 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q2221
                                       have q2786 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2785 q2571
                                       have q2787 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2786 q2682
                                       have q2788 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2787 q1610
                                       have q2789 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q2788 q2769
                                       have q2790 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2760 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2791 := RankCircuits.Cash.Proof.normNeg _ _ _ q2789 q2790
                                       have q2792 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 p.L) q2791 (@RankCircuits.Cash.Proof.ajs ℝ _ q1313 _)
                                       have q2793 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q2792 (Stage.gap_A p)
                                       have q2794 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2760 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2795 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2796 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2794 q2795 q62
                                       have q2797 := RankCircuits.Cash.L.negD _ _ 5 q2796 (RankCircuits.Cash.L.packD _ _ q2793)
                                       have q2798 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2762)
                                       have q2799 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1323 q2798
                                       have q2800 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2762 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2801 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2368 q2800 q62
                                       have q2803 := fun (q2759 : RankCircuits.Cash.L.D q2763 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q2764 q1318 q2766 q2799 _ _ 6 1 (RankCircuits.Cash.L.refute _ _ q2780)
                                         (@RankCircuits.Cash.L.topD ℝ q7 q1313) q2797 (RankCircuits.Cash.L.negD _ _ _ q2801 q2759) (@Eq.refl Bool true)
                                       have q2804 := @RankCircuits.Cash.L.unpackD ℝ q7 q2763 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q2803)
                                       have q2805 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨45000000, 0, 0⟩) rfl
                                       have q2806 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨45000000, 0, 0⟩) (⟨45000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1314) rfl
                                       have q2807 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨45000000, 0, 0⟩) (⟨0, 45000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2762) rfl
                                       have q2808 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2806 q2807 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q2809 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q2804 q2805 q2808
                                       have q2810 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1314 (⟨0, 14400, 0⟩) (⟨45000000, 0, 0⟩) (⟨44985600, 0, 0⟩) rfl
                                       let q2811 := RankCircuits.Cash.Proof.leaf ⟨44985600, 0, 0⟩ q1314
                                       have q2812 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2810 (@RankCircuits.Cash.Proof.aj ℝ q7 q2753 q2811)
                                       let q2813 := RankCircuits.Cash.Proof.node q2753 q2811
                                       let q2814 := RankCircuits.Cash.Proof.leaf ⟨0, 45000000, 0⟩ q2762
                                       have q2815 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2812 (@RankCircuits.Cash.Proof.aj ℝ q7 q2813 q2814)
                                       have q2816 := @RankCircuits.Cash.Proof.aj ℝ q7 q2756 (RankCircuits.Cash.Proof.node q2813 q2814)
                                       have q2817 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2815 q2816
                                       have q2818 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2749 q2758) q2809 q2817
                                       let q2819 := RankCircuits.Cash.Proof.node q2728 q2813
                                       have q2820 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2728 q2813) (@RankCircuits.Cash.Proof.aj ℝ q7 q2819 q2814)
                                       let q2821 := RankCircuits.Cash.Proof.node q2819 q2814
                                       have q2822 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2820 (@RankCircuits.Cash.Proof.aj ℝ q7 q2699 q2821)
                                       let q2823 := RankCircuits.Cash.Proof.node q2699 q2821
                                       have q2824 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2822 (@RankCircuits.Cash.Proof.aj ℝ q7 q2823 q2679)
                                       let q2825 := RankCircuits.Cash.Proof.node q2715 q2756
                                       let q2826 := RankCircuits.Cash.Proof.node q2823 q2679
                                       have q2827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2715 q2756) q2824 (@RankCircuits.Cash.Proof.aj ℝ q7 q2825 q2826)
                                       have q2828 := @RankCircuits.Cash.Proof.aj ℝ q7 q2718 (RankCircuits.Cash.Proof.node q2825 q2826)
                                       have q2829 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2827 q2828
                                       have q2830 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2736 q2818 q2829
                                       have q2831 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1618 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2832 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1618 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2833 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1618) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2762) (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ q1618) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2762) q2832 q2798
                                       have q2834 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1614 q2764 q2769 q2831 q2833
                                       have q2835 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2762 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2836 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2832 q2835 q62
                                       have q2837 := RankCircuits.Cash.L.negD _ _ 4 q2836 (RankCircuits.Cash.L.packD _ _ q2834)
                                       have q2838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1618) rfl
                                       have q2839 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2762) rfl
                                       let q2840 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2762
                                       have q2841 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2838 q2839 (@RankCircuits.Cash.Proof.aj ℝ q7 q1619 q2840)
                                       have q2842 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2841 q2837
                                       have q2843 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1619 q2840) RankCircuits.Cash.Proof.Kind.eq q2842
                                       have q2844 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 90000000, 0⟩) (⟨0, 90000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1618) rfl
                                       have q2845 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 90000000, 0⟩) (⟨45000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2762) rfl
                                       let q2846 := RankCircuits.Cash.Proof.leaf ⟨0, 90000000, 0⟩ q1618
                                       have q2847 := @RankCircuits.Cash.Proof.aj ℝ q7 q2846 (RankCircuits.Cash.Proof.leaf ⟨45000000, 0, 0⟩ q2762)
                                       have q2848 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2844 q2845 q2847
                                       have q2849 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2762 (⟨0, 45000000, 0⟩) (⟨45000000, 0, 0⟩) rfl
                                       have q2850 := @RankCircuits.Cash.Proof.left1 ℝ _ q2819 q2814 (RankCircuits.Cash.Proof.leaf ⟨45000000, 0, 0⟩ q2762) RankCircuits.Cash.Proof.z q2819 q2849 (@RankCircuits.Cash.Proof.azr ℝ q7 q2819)
                                       have q2851 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2850 (@RankCircuits.Cash.Proof.aj ℝ q7 q2699 q2819)
                                       let q2852 := RankCircuits.Cash.Proof.node q2699 q2819
                                       have q2853 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2851 (@RankCircuits.Cash.Proof.aj ℝ q7 q2852 q2679)
                                       let q2854 := RankCircuits.Cash.Proof.node q2852 q2679
                                       have q2855 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2853 (@RankCircuits.Cash.Proof.aj ℝ q7 q2825 q2854)
                                       have q2856 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2846 q2718) (RankCircuits.Cash.Proof.node q2825 q2854)
                                       have q2857 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2718 q2846) q2855 q2856
                                       have q2858 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q2830 (RankCircuits.Cash.Proof.heqMul _ _ _ q2843 q2848) q2857
                                       have q2859 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2576 (⟨360000000, 0, 0⟩) (⟨0, 360000000, 0⟩) rfl
                                       have q2860 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2859 (@RankCircuits.Cash.Proof.azl ℝ q7 q2651)
                                       have q2861 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2860 (@RankCircuits.Cash.Proof.aj ℝ q7 q2568 q2651)
                                       let q2862 := RankCircuits.Cash.Proof.node q2568 q2651
                                       have q2863 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2861 (@RankCircuits.Cash.Proof.aj ℝ q7 q2862 q2819)
                                       let q2864 := RankCircuits.Cash.Proof.node q2862 q2819
                                       have q2865 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2863 (@RankCircuits.Cash.Proof.aj ℝ q7 q2864 q2679)
                                       let q2866 := RankCircuits.Cash.Proof.node q2715 q2299
                                       let q2867 := RankCircuits.Cash.Proof.leaf ⟨0, 720000000, 0⟩ q2214
                                       have q2868 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2299 q2715) (@RankCircuits.Cash.Proof.aj ℝ q7 q2866 q2867)
                                       let q2869 := RankCircuits.Cash.Proof.node q2866 q2867
                                       have q2870 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q2868 (@RankCircuits.Cash.Proof.aj ℝ q7 q2869 q2756)
                                       let q2871 := RankCircuits.Cash.Proof.node q2869 q2756
                                       let q2872 := RankCircuits.Cash.Proof.node q2864 q2679
                                       have q2873 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2870 q2865 (@RankCircuits.Cash.Proof.aj ℝ q7 q2871 q2872)
                                       have q2874 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q375 (⟨0, 368639999968, 0⟩) (⟨0, 11520000000, 0⟩) (⟨0, 380159999968, 0⟩) rfl
                                       let q2875 := RankCircuits.Cash.Proof.leaf ⟨0, 380159999968, 0⟩ q375
                                       have q2876 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q2874 (@RankCircuits.Cash.Proof.aj ℝ q7 q2629 q2875)
                                       let q2877 := RankCircuits.Cash.Proof.node q2567 q2846
                                       let q2878 := RankCircuits.Cash.Proof.node q2629 q2875
                                       have q2879 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2567 q2846) q2876 (@RankCircuits.Cash.Proof.aj ℝ q7 q2877 q2878)
                                       have q2880 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2877 q2878) (RankCircuits.Cash.Proof.node q2871 q2872)
                                       have q2881 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2879 q2873 q2880
                                       have q2882 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q2666 q2858 q2881
                                       have q2883 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1141 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2884 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1141 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2885 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1141) q2217 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1141) RankCircuits.Cash.Proof.z q2217 q2884
                                         (@RankCircuits.Cash.Proof.azl ℝ q7 q2217)
                                       have q2886 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1137 q2219 q2230 q2883 q2885
                                       have q2887 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2884 q2255 q62
                                       have q2888 := RankCircuits.Cash.L.negD _ _ 4 q2887 (RankCircuits.Cash.L.packD _ _ q2886)
                                       have q2889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1141) rfl
                                       have q2890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2216) rfl
                                       let q2891 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2216
                                       have q2892 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2889 q2890 (@RankCircuits.Cash.Proof.aj ℝ q7 q1142 q2891)
                                       have q2893 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2892 q2888
                                       have q2894 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1142 q2891) RankCircuits.Cash.Proof.Kind.eq q2893
                                       have q2895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1440000000, 0⟩) (⟨0, 1440000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1141) rfl
                                       have q2896 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1440000000, 0⟩) (⟨720000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2216) rfl
                                       let q2897 := RankCircuits.Cash.Proof.leaf ⟨0, 1440000000, 0⟩ q1141
                                       let q2898 := RankCircuits.Cash.Proof.leaf ⟨720000000, 0, 0⟩ q2216
                                       have q2899 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2895 q2896 (@RankCircuits.Cash.Proof.aj ℝ q7 q2897 q2898)
                                       have q2900 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1749 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2901 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1749 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2902 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1731)
                                       have q2903 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2901 q2902
                                       have q2904 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1746 q1729 q100 q2900 q2903
                                       have q2905 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1731 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2906 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1749) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1731) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1749)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1731) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2901 q2905 q62
                                       have q2907 := RankCircuits.Cash.L.negD _ _ 4 q2906 (RankCircuits.Cash.L.packD _ _ q2904)
                                       have q2908 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1749) rfl
                                       have q2909 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1731) rfl
                                       let q2910 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1731
                                       have q2911 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2908 q2909 (@RankCircuits.Cash.Proof.aj ℝ q7 q1750 q2910)
                                       have q2912 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2911 q2907
                                       have q2913 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1750 q2910) RankCircuits.Cash.Proof.Kind.eq q2912
                                       have q2914 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1749) rfl
                                       have q2915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1731) rfl
                                       let q2916 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q1749
                                       let q2917 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q1731
                                       have q2918 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2914 q2915 (@RankCircuits.Cash.Proof.aj ℝ q7 q2916 q2917)
                                       have q2919 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2135 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2920 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2135 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q2921 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2285)
                                       have q2922 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q2920 q2921
                                       have q2923 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2131 q2284 q1391 q2919 q2922
                                       have q2924 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2285 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2925 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2135) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2285) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2135)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2285) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2920 q2924 q62
                                       have q2926 := RankCircuits.Cash.L.negD _ _ 4 q2925 (RankCircuits.Cash.L.packD _ _ q2923)
                                       have q2927 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2135) rfl
                                       have q2928 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2285) rfl
                                       let q2929 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q2285
                                       have q2930 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2927 q2928 (@RankCircuits.Cash.Proof.aj ℝ q7 q2136 q2929)
                                       have q2931 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q2930 q2926
                                       have q2932 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q2136 q2929) RankCircuits.Cash.Proof.Kind.eq q2931
                                       have q2933 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3686400, 0⟩) (⟨0, 3686400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2135) rfl
                                       have q2934 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3686400, 0⟩) (⟨1843200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2285) rfl
                                       let q2935 := RankCircuits.Cash.Proof.leaf ⟨0, 3686400, 0⟩ q2135
                                       let q2936 := RankCircuits.Cash.Proof.leaf ⟨1843200, 0, 0⟩ q2285
                                       have q2937 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2933 q2934 (@RankCircuits.Cash.Proof.aj ℝ q7 q2935 q2936)
                                       have q2938 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q1370))
                                       have q2939 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1430 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2940 := RankCircuits.Cash.Proof.normNeg _ _ _ q1413 q2939
                                       have q2941 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1968 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2942 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log q1370) q1969 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1968) q1964 q2941
                                       have q2943 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1968) q1435
                                       have q2944 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q2942 q2940 q2943
                                       have q2945 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q2944 q2938
                                       have q2946 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1968 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2947 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q1968) q1435 q1969 q2171 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2946 q1431 q62
                                       have q2948 := RankCircuits.Cash.L.negD _ _ 4 q2947 (RankCircuits.Cash.L.packD _ _ q2945)
                                       have q2949 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1969 q2171) RankCircuits.Cash.Proof.Kind.eq q2948
                                       have q2950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 450, 0⟩) (⟨0, 450, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1968) rfl
                                       have q2951 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 450, 0⟩) (⟨0, 450, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1430) rfl
                                       let q2952 := RankCircuits.Cash.Proof.leaf ⟨0, 450, 0⟩ q1968
                                       let q2953 := RankCircuits.Cash.Proof.leaf ⟨0, 450, 0⟩ q1430
                                       have q2954 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2950 q2951 (@RankCircuits.Cash.Proof.aj ℝ q7 q2952 q2953)
                                       have q2955 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2932 q2937) (RankCircuits.Cash.Proof.heqMul _ _ _ q2949 q2954)
                                         (@RankCircuits.Cash.Proof.right1 ℝ _ q2952 q2953 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q2935 q2936 q2953 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2936 q2953)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q2935 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q2952 _))
                                       have q2956 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2913 q2918) q2955 (@RankCircuits.Cash.Proof.both ℝ _ q2916 q2917 q2952 _ _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q2916 q2952) (@RankCircuits.Cash.Proof.right1 ℝ _ q2935 _ q2917 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2917 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2935 _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q2957 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2894 q2899) q2956 (@RankCircuits.Cash.Proof.both ℝ _ q2897 q2898 _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q2897 _) (@RankCircuits.Cash.Proof.right1 ℝ _ q2935 _ q2898 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q2898 _) (@RankCircuits.Cash.Proof.aj ℝ _ q2935 _))
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q2959 := RankCircuits.Cash.Proof.node q2436 (RankCircuits.Cash.Proof.node q1322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2669))
                                       have q2960 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2435 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2961 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q2669)
                                       have q2962 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1323 q2961
                                       have q2963 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2960 q2962 q2961
                                       have q2964 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q2432 q1318 q2668 q1385 (@RankCircuits.Cash.Proof.aj ℝ q7 q2436 q1322) q2963
                                       have q2967 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1387)
                                       have q2969 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1389)
                                       have q2971 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1391)
                                       have q2973 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1393)
                                       have q2976 := fun (q2974 : RankCircuits.Cash.L.D q1193 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1396 _ _ _ q2974 (@RankCircuits.Cash.L.topD ℝ q7 q1313)
                                         (RankCircuits.Cash.L.refute _ _ q2365) rfl
                                       have q2977 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q1195)
                                       have q2978 := RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q2976) q2977
                                       have q2980 := fun (q2972 : RankCircuits.Cash.L.D q1191 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1195 _ 5 _ q2972 q2973 q2978 rfl
                                       have q2982 := fun (q2970 : RankCircuits.Cash.L.D q2283 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1393 _ 5 _ q2970 q2971 (RankCircuits.Cash.L.refute _ _ q2980) rfl
                                       have q2984 := fun (q2968 : RankCircuits.Cash.L.D q2130 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1391 _ 5 _ q2968 q2969 (RankCircuits.Cash.L.refute _ _ q2982) rfl
                                       have q2986 := fun (q2966 : RankCircuits.Cash.L.D q2128 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1389 _ 5 _ q2966 q2967 (RankCircuits.Cash.L.refute _ _ q2984) rfl
                                       have q2988 := fun (q2965 : RankCircuits.Cash.L.D q2667 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q1387 _ _ _ q2965 (@RankCircuits.Cash.L.topD ℝ q7 q2667)
                                         (RankCircuits.Cash.L.refute _ _ q2986) rfl
                                       have q2989 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q2990 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2669 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q2991 := @RankCircuits.Cash.Proof.both ℝ _ q1322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q2669) q1315 (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ q2669) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2368 q2990 q62
                                       have q2992 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2989 q2991 q62
                                       have q2994 := fun (q2958 : RankCircuits.Cash.L.D q2959 3) => RankCircuits.Cash.L.orClash _ _ _ _ q2964 (RankCircuits.Cash.L.refute _ _ q2988) (RankCircuits.Cash.L.negD _ _ _ q2992 q2958)
                                       have q2995 := @RankCircuits.Cash.L.unpackD ℝ q7 q2959 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q2994)
                                       have q2996 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14745600, 0⟩) (⟨0, 14745600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2435) rfl
                                       have q2997 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 14745600, 0⟩) (⟨0, 14745600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1314) rfl
                                       have q2998 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 14745600, 0⟩) (⟨14745600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2669) rfl
                                       let q2999 := RankCircuits.Cash.Proof.leaf ⟨0, 14745600, 0⟩ q1314
                                       let q3000 := RankCircuits.Cash.Proof.leaf ⟨14745600, 0, 0⟩ q2669
                                       have q3001 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2997 q2998 (@RankCircuits.Cash.Proof.aj ℝ q7 q2999 q3000)
                                       let q3002 := RankCircuits.Cash.Proof.leaf ⟨0, 14745600, 0⟩ q2435
                                       have q3003 := @RankCircuits.Cash.Proof.aj ℝ q7 q3002 (RankCircuits.Cash.Proof.node q2999 q3000)
                                       have q3004 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q2996 q3001 q3003
                                       have q3005 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q2422 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q3006 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2422 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q3007 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1138)
                                       have q3008 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3006 q3007
                                       have q3009 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q2418 q1135 q2233 q3005 q3008
                                       have q3010 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q3011 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2422) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1138) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2422)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1138) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3006 q3010 q62
                                       have q3012 := RankCircuits.Cash.L.negD _ _ 4 q3011 (RankCircuits.Cash.L.packD _ _ q3009)
                                       have q3013 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2422) rfl
                                       have q3014 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1138) rfl
                                       let q3015 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1138
                                       have q3016 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3013 q3014 (@RankCircuits.Cash.Proof.aj ℝ q7 q2423 q3015)
                                       have q3017 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q3016 q3012
                                       have q3018 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q2423 q3015) RankCircuits.Cash.Proof.Kind.eq q3017
                                       have q3019 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5760000000, 0⟩) (⟨0, 5760000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2422) rfl
                                       have q3020 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5760000000, 0⟩) (⟨2880000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1138) rfl
                                       let q3021 := RankCircuits.Cash.Proof.leaf ⟨0, 5760000000, 0⟩ q2422
                                       let q3022 := RankCircuits.Cash.Proof.leaf ⟨2880000000, 0, 0⟩ q1138
                                       have q3023 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3019 q3020 (@RankCircuits.Cash.Proof.aj ℝ q7 q3021 q3022)
                                       have q3024 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2995 q3004) (RankCircuits.Cash.Proof.heqMul _ _ _ q3018 q3023)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q3002 _ q3021 q3022 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q3002 q3021) (@RankCircuits.Cash.Proof.left1 ℝ _ q2999 q3000 q3022 _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q3000 q3022) (@RankCircuits.Cash.Proof.aj ℝ _ q2999 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q3025 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1309 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q3026 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1309 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q3027 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1718)
                                       have q3028 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3026 q3027
                                       have q3029 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1319 q1717 q1330 q3025 q3028
                                       have q3030 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1718 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q3031 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1309) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1718) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1309)
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1718) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3026 q3030 q62
                                       have q3032 := RankCircuits.Cash.L.negD _ _ 4 q3031 (RankCircuits.Cash.L.packD _ _ q3029)
                                       have q3033 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1309) rfl
                                       have q3034 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1718) rfl
                                       let q3035 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1718
                                       have q3036 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3033 q3034 (@RankCircuits.Cash.Proof.aj ℝ q7 q1310 q3035)
                                       have q3037 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q3036 q3032
                                       have q3038 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q1310 q3035) RankCircuits.Cash.Proof.Kind.eq q3037
                                       have q3039 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 230400, 0⟩) (⟨0, 230400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1309) rfl
                                       have q3040 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 230400, 0⟩) (⟨115200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1718) rfl
                                       let q3041 := RankCircuits.Cash.Proof.leaf ⟨0, 230400, 0⟩ q1309
                                       let q3042 := RankCircuits.Cash.Proof.leaf ⟨115200, 0, 0⟩ q1718
                                       have q3043 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3039 q3040 (@RankCircuits.Cash.Proof.aj ℝ q7 q3041 q3042)
                                       have q3044 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q496 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q3045 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q496 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q3046 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q496) q733 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q496) RankCircuits.Cash.Proof.z q733 q3045
                                         (@RankCircuits.Cash.Proof.azl ℝ q7 q733)
                                       have q3047 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q501 q735 q234 q3044 q3046
                                       have q3048 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3045 q743 q62
                                       have q3049 := RankCircuits.Cash.L.negD _ _ 4 q3048 (RankCircuits.Cash.L.packD _ _ q3047)
                                       have q3050 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q496) rfl
                                       have q3051 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q732) rfl
                                       let q3052 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q732
                                       have q3053 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3050 q3051 (@RankCircuits.Cash.Proof.aj ℝ q7 q497 q3052)
                                       have q3054 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q89 q3053 q3049
                                       have q3055 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q497 q3052) RankCircuits.Cash.Proof.Kind.eq q3054
                                       have q3056 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 57599999995136, 0⟩) (⟨0, 57599999995136, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q496) rfl
                                       have q3057 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 57599999995136, 0⟩) (⟨28799999997568, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q732) rfl
                                       let q3058 := RankCircuits.Cash.Proof.leaf ⟨0, 57599999995136, 0⟩ q496
                                       let q3059 := RankCircuits.Cash.Proof.leaf ⟨28799999997568, 0, 0⟩ q732
                                       have q3060 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3056 q3057 (@RankCircuits.Cash.Proof.aj ℝ q7 q3058 q3059)
                                       have q3061 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q3038 q3043) (RankCircuits.Cash.Proof.heqMul _ _ _ q3055 q3060)
                                         (@RankCircuits.Cash.Proof.both ℝ _ q3041 q3042 q3058 q3059 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q3041 q3058) (@RankCircuits.Cash.Proof.aj ℝ _ q3042 q3059) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       let q3062 := RankCircuits.Cash.Proof.node q3000 q3022
                                       let q3063 := RankCircuits.Cash.Proof.node q3042 q3059
                                       let q3064 := RankCircuits.Cash.Proof.node q3062 q3063
                                       have q3065 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q3062 q3063) (@RankCircuits.Cash.Proof.aj ℝ q7 q2999 q3064)
                                       let q3066 := RankCircuits.Cash.Proof.node q3021 q3002
                                       let q3067 := RankCircuits.Cash.Proof.node q2999 q3064
                                       have q3068 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3065 (@RankCircuits.Cash.Proof.aj ℝ q7 q3066 q3067)
                                       have q3069 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3058 q3041) (RankCircuits.Cash.Proof.node q3066 q3067)
                                       have q3070 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3068 q3069
                                       have q3071 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q3024 q3061 q3070
                                       let q3072 := RankCircuits.Cash.Proof.node q3058 q2897
                                       have q3073 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2897 q3058) (@RankCircuits.Cash.Proof.aj ℝ q7 q3072 q3041)
                                       let q3074 := RankCircuits.Cash.Proof.node q3072 q3041
                                       let q3075 := RankCircuits.Cash.Proof.node q2916 q2952
                                       have q3076 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3073 (@RankCircuits.Cash.Proof.aj ℝ q7 q3074 q3075)
                                       let q3077 := RankCircuits.Cash.Proof.node q2898 (RankCircuits.Cash.Proof.node q2917 (RankCircuits.Cash.Proof.node q2936 q2953))
                                       let q3078 := RankCircuits.Cash.Proof.node q3077 q3064
                                       have q3079 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q3077 q3064) (@RankCircuits.Cash.Proof.aj ℝ q7 q2999 q3078)
                                       let q3080 := RankCircuits.Cash.Proof.node q2935 q3066
                                       let q3081 := RankCircuits.Cash.Proof.node q2999 q3078
                                       have q3082 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2935 q3066) q3079 (@RankCircuits.Cash.Proof.aj ℝ q7 q3080 q3081)
                                       have q3083 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3074 q3075) (RankCircuits.Cash.Proof.node q3080 q3081)
                                       have q3084 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3076 q3082 q3083
                                       have q3085 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q2957 q3071 q3084
                                       let q3086 := RankCircuits.Cash.Proof.node q2567 q3041
                                       have q3087 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2567 q3041) (@RankCircuits.Cash.Proof.aj ℝ q7 q3086 q2846)
                                       let q3088 := RankCircuits.Cash.Proof.node q3086 q2846
                                       have q3089 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3087 (@RankCircuits.Cash.Proof.aj ℝ q7 q3072 q3088)
                                       let q3090 := RankCircuits.Cash.Proof.node q2878 q2952
                                       have q3091 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2878 q2952) (@RankCircuits.Cash.Proof.aj ℝ q7 q2916 q3090)
                                       have q3092 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3072 q3088) (RankCircuits.Cash.Proof.node q2916 q3090)
                                       have q3093 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3089 q3091 q3092
                                       let q3094 := RankCircuits.Cash.Proof.node q2935 q2299
                                       have q3095 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q2299 q2935) (@RankCircuits.Cash.Proof.aj ℝ q7 q2715 q3094)
                                       let q3096 := RankCircuits.Cash.Proof.node q2715 q3094
                                       have q3097 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3095 (@RankCircuits.Cash.Proof.aj ℝ q7 q3096 q2867)
                                       have q3098 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3096 q2867) (RankCircuits.Cash.Proof.node q3066 q2756)
                                       have q3099 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3097 (@RankCircuits.Cash.Proof.ajs ℝ q7 q2756 q3066) q3098
                                       have q3100 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1314 (⟨44985600, 0, 0⟩) (⟨0, 14745600, 0⟩) (⟨30240000, 0, 0⟩) rfl
                                       let q3101 := RankCircuits.Cash.Proof.leaf ⟨30240000, 0, 0⟩ q1314
                                       have q3102 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3100 (@RankCircuits.Cash.Proof.aj ℝ q7 q2753 q3101)
                                       let q3103 := RankCircuits.Cash.Proof.node q2753 q3101
                                       have q3104 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3102 (@RankCircuits.Cash.Proof.aj ℝ q7 q2728 q3103)
                                       have q3105 := @RankCircuits.Cash.Proof.aj ℝ q7 q2862 (RankCircuits.Cash.Proof.node q2728 q3103)
                                       have q3106 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3104 q3105
                                       have q3107 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2669 (⟨0, 14745600, 0⟩) (⟨14745600, 0, 0⟩) rfl
                                       have q3108 := @RankCircuits.Cash.Proof.right0 ℝ _ q3000 q3022 q2679 RankCircuits.Cash.Proof.z q3022 q3107 (@RankCircuits.Cash.Proof.azl ℝ q7 q3022)
                                       let q3109 := RankCircuits.Cash.Proof.node q3022 q3063
                                       have q3110 := @RankCircuits.Cash.Proof.right0 ℝ _ q3062 q3063 q2679 q3022 q3109 q3108 (@RankCircuits.Cash.Proof.aj ℝ q7 q3022 q3063)
                                       have q3111 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3110 (@RankCircuits.Cash.Proof.aj ℝ q7 q3077 q3109)
                                       have q3112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3106 q3111 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3099 q3112 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3093 q3113 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3115 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q2882 q3085 q3114
                                       have q3116 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3072
                                       let q3117 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3072
                                       have q3118 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3116 (@RankCircuits.Cash.Proof.aj ℝ q7 q3117 q2380)
                                       let q3119 := RankCircuits.Cash.Proof.node q3117 q2380
                                       have q3120 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3118 (@RankCircuits.Cash.Proof.aj ℝ q7 q3119 q2413)
                                       let q3121 := RankCircuits.Cash.Proof.node q2115 q2567
                                       let q3122 := RankCircuits.Cash.Proof.node q3041 q2163
                                       have q3123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2115 q2567) (@RankCircuits.Cash.Proof.ajs ℝ q7 q2163 q3041) (@RankCircuits.Cash.Proof.aj ℝ q7 q3121 q3122)
                                       let q3124 := RankCircuits.Cash.Proof.node q3121 q3122
                                       have q3125 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3123 (@RankCircuits.Cash.Proof.aj ℝ q7 q3124 q2846)
                                       have q3126 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3119 q2413) (RankCircuits.Cash.Proof.node q3124 q2846)
                                       have q3127 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3120 q3125 q3126
                                       have q3128 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q375 (⟨0, 23759999998, 0⟩) (⟨0, 380159999968, 0⟩) (⟨0, 403919999966, 0⟩) rfl
                                       let q3129 := RankCircuits.Cash.Proof.leaf ⟨0, 403919999966, 0⟩ q375
                                       have q3130 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q3128 (@RankCircuits.Cash.Proof.aj ℝ q7 q2629 q3129)
                                       let q3131 := RankCircuits.Cash.Proof.node q2629 q3129
                                       have q3132 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3130 (@RankCircuits.Cash.Proof.aj ℝ q7 q3131 q2952)
                                       have q3133 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q2209 q2916) (RankCircuits.Cash.Proof.node q3131 q2952)
                                       have q3134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q2209 q2916) q3132 q3133
                                       have q3135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3127 q3134 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3136 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q820 (⟨11519999999, 0, 0⟩) (⟨0, 11520000000, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q3137 := RankCircuits.Cash.Proof.node q824 q2116
                                       have q3138 := @RankCircuits.Cash.Proof.left0 ℝ _ q2096 q2116 q2715 q824 q3137 q3136 (@RankCircuits.Cash.Proof.aj ℝ q7 q824 q2116)
                                       have q3139 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3138 (@RankCircuits.Cash.Proof.aj ℝ q7 q3137 q1072)
                                       have q3140 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2135 (⟨3686400, 0, 0⟩) (⟨0, 3686400, 0⟩) rfl
                                       have q3141 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1432 (⟨0, 194, 0⟩) (⟨2, 0, 0⟩) (⟨0, 192, 0⟩) rfl
                                       let q3142 := RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ q1432
                                       have q3143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3140 q3141 (@RankCircuits.Cash.Proof.azl ℝ q7 q3142)
                                       let q3144 := RankCircuits.Cash.Proof.node q3137 q1072
                                       have q3145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3139 q3143 (@RankCircuits.Cash.Proof.aj ℝ q7 q3144 q3142)
                                       have q3146 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2214 (⟨720000000, 0, 0⟩) (⟨0, 720000000, 0⟩) rfl
                                       have q3147 := @RankCircuits.Cash.Proof.left1 ℝ _ q2210 q2266 q2867 RankCircuits.Cash.Proof.z q2210 q3146 (@RankCircuits.Cash.Proof.azr ℝ q7 q2210)
                                       have q3148 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3144 q3142) q2210
                                       have q3149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3145 q3147 q3148
                                       have q3150 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2422 (⟨5760000000, 0, 0⟩) (⟨0, 5760000000, 0⟩) rfl
                                       have q3151 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2435 (⟨14745600, 0, 0⟩) (⟨0, 14745600, 0⟩) rfl
                                       have q3152 := @RankCircuits.Cash.Proof.both ℝ _ q2429 q2442 q3021 q3002 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3150 q3151 q62
                                       have q3153 := @RankCircuits.Cash.Proof.left1 ℝ _ q2446 q2447 q3066 RankCircuits.Cash.Proof.z q2446 q3152 (@RankCircuits.Cash.Proof.azr ℝ q7 q2446)
                                       have q3154 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2475 (⟨14400, 0, 0⟩) (⟨0, 14400, 0⟩) rfl
                                       have q3155 := @RankCircuits.Cash.Proof.both ℝ _ q2453 q2491 q3066 q2756 q2446 RankCircuits.Cash.Proof.z q2446 q3153 q3154 (@RankCircuits.Cash.Proof.azr ℝ q7 q2446)
                                       have q3156 := @RankCircuits.Cash.Proof.left1 ℝ _ q2341 (RankCircuits.Cash.Proof.node q2453 q2491) (RankCircuits.Cash.Proof.node q3066 q2756) q2446 (RankCircuits.Cash.Proof.node q2341 q2446) q3155
                                         (@RankCircuits.Cash.Proof.aj ℝ q7 q2341 q2446)
                                       have q3157 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3149 q3156 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3158 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2315 (⟨0, 23039999998, 0⟩) (⟨23039999998, 0, 0⟩) rfl
                                       have q3159 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2461 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have q3160 := @RankCircuits.Cash.Proof.right0 ℝ _ q2464 q2649 q2465 RankCircuits.Cash.Proof.z q2649 q3159 (@RankCircuits.Cash.Proof.azl ℝ q7 q2649)
                                       have q3161 := @RankCircuits.Cash.Proof.both ℝ _ q2336 q2465 q2568 q2651 RankCircuits.Cash.Proof.z q2649 q2649 q3158 q3160 (@RankCircuits.Cash.Proof.azl ℝ q7 q2649)
                                       have q3162 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2132 (⟨0, 7372800, 0⟩) (⟨7372800, 0, 0⟩) rfl
                                       have q3163 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2419 (⟨0, 11520000000, 0⟩) (⟨11520000000, 0, 0⟩) rfl
                                       have q3164 := @RankCircuits.Cash.Proof.right1 ℝ _ q2700 q2716 q2430 RankCircuits.Cash.Proof.z q2700 q3163 (@RankCircuits.Cash.Proof.azr ℝ q7 q2700)
                                       have q3165 := @RankCircuits.Cash.Proof.both ℝ _ q2143 q2430 q2678 q2721 RankCircuits.Cash.Proof.z q2700 q2700 q3162 q3164 (@RankCircuits.Cash.Proof.azl ℝ q7 q2700)
                                       have q3166 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2384 (⟨0, 14400, 0⟩) (⟨14400, 0, 0⟩) rfl
                                       have q3167 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q1314 (⟨0, 29952000, 0⟩) (⟨30240000, 0, 0⟩) (⟨288000, 0, 0⟩) rfl
                                       let q3168 := RankCircuits.Cash.Proof.leaf ⟨288000, 0, 0⟩ q1314
                                       have q3169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3166 q3167 (@RankCircuits.Cash.Proof.azl ℝ q7 q3168)
                                       have q3170 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3165 q3169 (@RankCircuits.Cash.Proof.aj ℝ q7 q2700 q3168)
                                       have q3171 := @RankCircuits.Cash.Proof.aj ℝ q7 q2649 (RankCircuits.Cash.Proof.node q2700 q3168)
                                       have q3172 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3161 q3170 q3171
                                       have q3173 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2216 (⟨0, 720000000, 0⟩) (⟨720000000, 0, 0⟩) rfl
                                       have q3174 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2285 (⟨0, 1843200, 0⟩) (⟨1843200, 0, 0⟩) rfl
                                       have q3175 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1430 (⟨450, 0, 0⟩) (⟨0, 450, 0⟩) rfl
                                       have q3176 := @RankCircuits.Cash.Proof.both ℝ _ q2295 q2186 q2936 q2953 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3174 q3175 q62
                                       have q3177 := @RankCircuits.Cash.Proof.right1 ℝ _ q2917 (RankCircuits.Cash.Proof.node q2936 q2953) q2546 RankCircuits.Cash.Proof.z q2917 q3176 (@RankCircuits.Cash.Proof.azr ℝ q7 q2917)
                                       have q3178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3173 q3177 (@RankCircuits.Cash.Proof.azl ℝ q7 q2917)
                                       have q3179 := @RankCircuits.Cash.Proof.right0 ℝ _ q3077 q3109 (RankCircuits.Cash.Proof.node q2267 q2546) q2917 (RankCircuits.Cash.Proof.node q2917 q3109) q3178
                                         (@RankCircuits.Cash.Proof.aj ℝ q7 q2917 q3109)
                                       have q3180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3172 q3179 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3157 q3180 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3182 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3135 q3181 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3184 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q496 (⟨57599999995136, 0, 0⟩) (⟨0, 57599999995136, 0⟩) rfl
                                       have q3185 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1141 (⟨1440000000, 0, 0⟩) (⟨0, 1440000000, 0⟩) rfl
                                       have q3186 := @RankCircuits.Cash.Proof.both ℝ _ q1126 q1148 q3058 q2897 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3184 q3185 q62
                                       have q3187 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1151 (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3072 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q449 q3186 q62
                                       have q3188 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1199 (⟨460800, 0, 0⟩) (⟨0, 460800, 0⟩) rfl
                                       have q3189 := @RankCircuits.Cash.Proof.both ℝ _ q1676 q1206 q3117 q2380 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3187 q3188 q62
                                       have q3190 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q544 (⟨1799999999848, 0, 0⟩) (⟨0, 1799999999848, 0⟩) rfl
                                       have q3191 := @RankCircuits.Cash.Proof.both ℝ _ q1680 q1245 q3119 q2413 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3189 q3190 q62
                                       have q3192 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1267 (⟨1800, 0, 0⟩) (⟨0, 1800, 0⟩) rfl
                                       have q3193 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q580 (⟨46079999996, 0, 0⟩) (⟨0, 46079999996, 0⟩) rfl
                                       have q3194 := @RankCircuits.Cash.Proof.both ℝ _ q1283 q1291 q2115 q2567 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3192 q3193 q62
                                       have q3195 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1309 (⟨230400, 0, 0⟩) (⟨0, 230400, 0⟩) rfl
                                       have q3196 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1535 (⟨57600, 0, 0⟩) (⟨0, 57600, 0⟩) rfl
                                       have q3197 := @RankCircuits.Cash.Proof.both ℝ _ q1481 q1552 q3041 q2163 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3195 q3196 q62
                                       have q3198 := @RankCircuits.Cash.Proof.both ℝ _ q1690 q2038 q3121 q3122 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3194 q3197 q62
                                       have q3199 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1618 (⟨90000000, 0, 0⟩) (⟨0, 90000000, 0⟩) rfl
                                       have q3200 := @RankCircuits.Cash.Proof.both ℝ _
                                         (RankCircuits.Cash.Proof.node q1690 q2038) q1625 q3124 q2846 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3198 q3199 q62
                                       have q3201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3191 q3200 q62
                                       have q3202 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1734 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                       have q3203 := @RankCircuits.Cash.Proof.left0 ℝ _ q1741 q451 q2209 RankCircuits.Cash.Proof.z q451 q3202 (@RankCircuits.Cash.Proof.azl ℝ q7 q451)
                                       have q3204 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1749 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                       have q3205 := @RankCircuits.Cash.Proof.both ℝ _ q2054 q1765 q2209 q2916 q451 RankCircuits.Cash.Proof.z q451 q3203 q3204 (@RankCircuits.Cash.Proof.azr ℝ q7 q451)
                                       have q3206 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1877 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q3207 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q375 (⟨403919999966, 0, 0⟩) (⟨0, 403919999966, 0⟩) rfl
                                       have q3208 := @RankCircuits.Cash.Proof.both ℝ _ q1884 q2067 q2629 q3129 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3206 q3207 q62
                                       have q3209 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1968 (⟨450, 0, 0⟩) (⟨0, 450, 0⟩) rfl
                                       have q3210 := @RankCircuits.Cash.Proof.both ℝ _
                                         (RankCircuits.Cash.Proof.node q1884 q2067) q1975 q3131 q2952 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3208 q3209 q62
                                       have q3211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3205 q3210 (@RankCircuits.Cash.Proof.azr ℝ q7 q451)
                                       have q3212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3201 q3211 (@RankCircuits.Cash.Proof.azl ℝ q7 q451)
                                       have q3213 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1965 (⟨0, 900, 0⟩) (⟨900, 0, 0⟩) rfl
                                       have q3214 := @RankCircuits.Cash.Proof.both ℝ _ q828 q1976 q824 q2116 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q821 q3213 q62
                                       have q3215 := @RankCircuits.Cash.Proof.right0 ℝ _ q3137 q1072 q2026 RankCircuits.Cash.Proof.z q1072 q3214 (@RankCircuits.Cash.Proof.azl ℝ q7 q1072)
                                       have q3216 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1432 (⟨192, 0, 0⟩) (⟨0, 192, 0⟩) rfl
                                       have q3217 := @RankCircuits.Cash.Proof.both ℝ _ q2026 q2074 q3144 q3142 q1072 RankCircuits.Cash.Proof.z q1072 q3215 q3216 (@RankCircuits.Cash.Proof.azr ℝ q7 q1072)
                                       have q3218 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1874 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                       have q3219 := @RankCircuits.Cash.Proof.both ℝ _ q2076 q1885 (RankCircuits.Cash.Proof.node q3144 q3142) q2210 q1072 RankCircuits.Cash.Proof.z q1072 q3217 q3218 (@RankCircuits.Cash.Proof.azr ℝ q7 q1072)
                                       have q3220 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1196 (⟨0, 921600, 0⟩) (⟨921600, 0, 0⟩) rfl
                                       have q3221 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1770 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                       have q3222 := @RankCircuits.Cash.Proof.both ℝ _ q1207 q1789 q2294 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 128, 0⟩ q1770) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3220 q3221 q62
                                       have q3223 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1837 (⟨0, 460800, 0⟩) (⟨460800, 0, 0⟩) rfl
                                       have q3224 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1215 (⟨0, 7200, 0⟩) (⟨7200, 0, 0⟩) rfl
                                       have q3225 := @RankCircuits.Cash.Proof.both ℝ _ q1846 q1226 q2377 q2393 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3223 q3224 q62
                                       have q3226 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q662 (⟨0, 899999999924, 0⟩) (⟨899999999924, 0, 0⟩) rfl
                                       have q3227 := @RankCircuits.Cash.Proof.both ℝ _ q2078 q1632
                                         (RankCircuits.Cash.Proof.node q2377 q2393) q2414 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3225 q3226 q62
                                       have q3228 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3222 q3227 q62
                                       have q3229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3219 q3228 (@RankCircuits.Cash.Proof.azr ℝ q7 q1072)
                                       have q3230 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1731 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                       have q3231 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1138 (⟨0, 2880000000, 0⟩) (⟨2880000000, 0, 0⟩) rfl
                                       have q3232 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1718 (⟨0, 115200, 0⟩) (⟨115200, 0, 0⟩) rfl
                                       have q3233 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q732 (⟨0, 28799999997568, 0⟩) (⟨28799999997568, 0, 0⟩) rfl
                                       have q3234 := @RankCircuits.Cash.Proof.both ℝ _ q1727 q1606 q3042 q3059 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3232 q3233 q62
                                       have q3235 := @RankCircuits.Cash.Proof.both ℝ _ q1149 q2085 q3022 q3063 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3231 q3234 q62
                                       have q3236 := @RankCircuits.Cash.Proof.both ℝ _ q1742 q2087 q2917 q3109 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3230 q3235 q62
                                       have q3237 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1945 (⟨0, 92159999992, 0⟩) (⟨92159999992, 0, 0⟩) rfl
                                       have q3238 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1615 (⟨0, 180000000, 0⟩) (⟨180000000, 0, 0⟩) rfl
                                       have q3239 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q1314 (⟨0, 288000, 0⟩) (⟨288000, 0, 0⟩) rfl
                                       have q3240 := @RankCircuits.Cash.Proof.both ℝ _ q1626 q1579 q2700 q3168 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3238 q3239 q62
                                       have q3241 := @RankCircuits.Cash.Proof.both ℝ _ q1954 q1663 q2649
                                         (RankCircuits.Cash.Proof.node q2700 q3168) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q3237 q3240 q62
                                       have q3242 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3241 q3236 q62
                                       have q3243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3229 q3242 (@RankCircuits.Cash.Proof.azr ℝ q7 q1072)
                                       have q3244 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3212 q3243 (@RankCircuits.Cash.Proof.aj ℝ q7 q451 q1072)
                                       have q3246 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q3247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q453 q3246 q62
                                       have q3249 := fun (q1113 : RankCircuits.Cash.L.D q1114 1) => have q2119 := (@RankCircuits.Cash.L.unpackD ℝ q7 q1114 RankCircuits.Cash.Proof.Kind.gt q1113 :);
                                         have q2127 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q2118 q2119 q2126 :);
                                         have q2192 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q2127 q2178 q2191 :);
                                         have q2282 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q2192 q2270 q2281 :);
                                         have q2552 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q2282 q2514 q2551 :);
                                         have q3183 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q2552 q3115 q3182 :);
                                         have q3245 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q2093 q3183 q3244 :);
                                         have q3248 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q1122 q3245 q3247 :); (RankCircuits.Cash.Proof.hfalse q3248 :)
                                       have q3250 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1115 (@RankCircuits.Cash.Proof.azl ℝ q7 q457)
                                       have q3251 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q3250 (@RankCircuits.Cash.Proof.azl ℝ q7 q457)
                                       have q3252 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q300 (@RankCircuits.Cash.Proof.azl ℝ q7 q451)
                                       have q3253 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3252 q1115 (@RankCircuits.Cash.Proof.azr ℝ q7 q451)
                                       have q3254 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q3255 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3254 (@RankCircuits.Cash.Proof.azr ℝ q7 q9)
                                       have q3257 := fun (q1071 : RankCircuits.Cash.L.D q1073 6) => RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ q7 q9 q12) q24 q25 q158 q1074 q3251 q3253 q3255 q1089 _ _ _ _ _ _ (RankCircuits.Cash.L.refute _ _ q1112) (@RankCircuits.Cash.L.topD ℝ q7 q9)
                                         (@RankCircuits.Cash.L.topD ℝ q7 q12) (RankCircuits.Cash.L.refute _ _ q3249) q1071 (@RankCircuits.Cash.L.topD ℝ q7 q1087) (@Eq.refl Bool true)
                                       have q3258 := @RankCircuits.Cash.L.unpackD ℝ q7 q1073 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q3257)
                                       have q3259 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q1070 q3258 (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1072 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q828 _ q1072 _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q828 q1072) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q3260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q375) rfl
                                       have q3261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q1064) rfl
                                       have q3262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2315) rfl
                                       let q3263 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q2315
                                       have q3264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3261 q3262 (@RankCircuits.Cash.Proof.aj ℝ q7 q1067 q3263)
                                       have q3265 := @RankCircuits.Cash.Proof.aj ℝ q7 q786 (RankCircuits.Cash.Proof.node q1067 q3263)
                                       have q3266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3260 q3264 q3265
                                       have q3267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q544) rfl
                                       have q3268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q662) rfl
                                       let q3269 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q544
                                       let q3270 := RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q662
                                       have q3271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3267 q3268 (@RankCircuits.Cash.Proof.aj ℝ q7 q3269 q3270)
                                       let q3272 := RankCircuits.Cash.Proof.node q1067 q3270
                                       have q3273 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q1067 q3270) (@RankCircuits.Cash.Proof.aj ℝ q7 q3272 q3263)
                                       have q3274 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3269 q786) (RankCircuits.Cash.Proof.node q3272 q3263)
                                       have q3275 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q786 q3269) q3273 q3274
                                       have q3276 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2331 q3266) (RankCircuits.Cash.Proof.heqMul _ _ _ q2410 q3271) q3275
                                       have q3277 := @RankCircuits.Cash.Proof.right0 ℝ _ q1067 q3270 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1064) RankCircuits.Cash.Proof.z q3270 q1066 (@RankCircuits.Cash.Proof.azl ℝ q7 q3270)
                                       let q3278 := RankCircuits.Cash.Proof.node q828 q1072
                                       have q3279 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3277 (@RankCircuits.Cash.Proof.aj ℝ q7 q3278 q3270)
                                       let q3280 := RankCircuits.Cash.Proof.node q3278 q3270
                                       have q3281 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3279 (@RankCircuits.Cash.Proof.aj ℝ q7 q3280 q3263)
                                       have q3282 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3269
                                       let q3283 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3269
                                       let q3284 := RankCircuits.Cash.Proof.node q451 q786
                                       have q3285 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3282 (@RankCircuits.Cash.Proof.aj ℝ q7 q451 q786) (@RankCircuits.Cash.Proof.aj ℝ q7 q3283 q3284)
                                       have q3286 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3283 q3284) (RankCircuits.Cash.Proof.node q3280 q3263)
                                       have q3287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3285 q3281 q3286
                                       have q3288 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q3259 q3276 q3287
                                       let q3290 := RankCircuits.Cash.Proof.node q869 q587
                                       let q3291 := RankCircuits.Cash.Proof.node q3290 q855
                                       have q3292 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q868 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q3293 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3292 q376 q62
                                       have q3294 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q884 q380) q862 q3290 RankCircuits.Cash.Proof.z q862 q3293 (@RankCircuits.Cash.Proof.azl ℝ q7 q862)
                                       have q3295 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q866 q191 (RankCircuits.Cash.L.linkGiven _ _ _ q49 q851) q48 (@RankCircuits.Cash.Proof.aj ℝ q7 q869 q587) q3294
                                       have q3299 := fun (q3297 : RankCircuits.Cash.L.D q865 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _ (RankCircuits.Cash.L.refute _ _ q692) (RankCircuits.Cash.L.refute _ _ q692) q3297 rfl
                                       have q3301 := fun (q3296 : RankCircuits.Cash.L.D q75 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q48 _ _ _ (RankCircuits.Cash.L.refute _ _ q3299) (RankCircuits.Cash.L.refute _ _ q383) q3296 rfl
                                       have q3302 := @RankCircuits.Cash.L.weaken ℝ _ q75 1 3 rfl (RankCircuits.Cash.L.refute _ _ q3301)
                                       have q3304 := fun (q3289 : RankCircuits.Cash.L.D q3291 3) => RankCircuits.Cash.L.orClash _ _ _ _ q3295 q3302 (@RankCircuits.Cash.L.negD ℝ _ q3291 _ 3
                                         (@RankCircuits.Cash.Proof.both ℝ _ q3290 q855 _ q862 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q869 q587 q884 q380 _ _ _ q872 q2253 q62) q859 q62) q3289)
                                       have q3305 := @RankCircuits.Cash.L.unpackD ℝ q7 q3291 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q3304)
                                       have q3306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q580) rfl
                                       have q3307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q2315) rfl
                                       let q3308 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q580
                                       let q3309 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q2315
                                       have q3310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3306 q3307 (@RankCircuits.Cash.Proof.aj ℝ q7 q3308 q3309)
                                       let q3311 := RankCircuits.Cash.Proof.node q3309 q855
                                       have q3312 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3308 q3290) q3311
                                       have q3313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q3308 q3290) (@RankCircuits.Cash.Proof.aj ℝ q7 q3309 q855) q3312
                                       have q3314 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q2564 q3310) q3305 q3313
                                       have q3317 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q5)
                                       have q3324 := RankCircuits.Cash.L.negD _ _ _ q70 (RankCircuits.Cash.L.refute _ _ q3301)
                                       have q3326 := fun (q3322 : q5 ≤ 0) => have q3323 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 q3322 :); have q3325 := (RankCircuits.Cash.L.intersect _ 5 2
                                         (RankCircuits.Cash.L.packD _ _ q3323) q3324 :); (RankCircuits.Cash.L.botD _ q3325 :)
                                       have q3327 := fun (q3316 : RankCircuits.Cash.L.D q59 6) => have q3321 := (fun (q3318 : 0 < q50) => have q3319 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q64 q3318 :);
                                         have q3320 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q3319) q3316 :); (RankCircuits.Cash.L.botD _ q3320 :) :); (Or.elim (And.left (And.right q3317)) q3321 q3326 :)
                                       have q3332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 384, 0⟩) (⟨0, 384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q496) rfl
                                       have q3333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 384, 0⟩) (⟨192, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q732) rfl
                                       let q3334 := RankCircuits.Cash.Proof.leaf ⟨0, 384, 0⟩ q496
                                       let q3335 := RankCircuits.Cash.Proof.leaf ⟨192, 0, 0⟩ q732
                                       have q3336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q3332 q3333 (@RankCircuits.Cash.Proof.aj ℝ q7 q3334 q3335)
                                       let q3337 := RankCircuits.Cash.Proof.node q3335 q137
                                       have q3338 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3334 q856) q3337
                                       have q3339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q3334 q856) (@RankCircuits.Cash.Proof.aj ℝ q7 q3335 q137) q3338
                                       let q3341 := RankCircuits.Cash.Proof.node q856 q869
                                       have q3342 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q869 q856) (@RankCircuits.Cash.Proof.aj ℝ q7 q3341 q587)
                                       let q3343 := RankCircuits.Cash.Proof.node q3334 q3308
                                       let q3344 := RankCircuits.Cash.Proof.node q3341 q587
                                       have q3345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q3308 q3334) q3342 (@RankCircuits.Cash.Proof.aj ℝ q7 q3343 q3344)
                                       have q3346 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3343 q3344) (RankCircuits.Cash.Proof.node q3311 q3337)
                                       have q3347 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3345 (@RankCircuits.Cash.Proof.aj ℝ q7 q3311 q3337) q3346
                                       have q3349 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3334
                                       let q3350 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3334
                                       have q3351 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q3349 (@RankCircuits.Cash.Proof.aj ℝ q7 q3350 q3269)
                                       let q3352 := RankCircuits.Cash.Proof.node q3350 q3269
                                       have q3353 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3351 (@RankCircuits.Cash.Proof.aj ℝ q7 q3352 q3308)
                                       have q3354 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q375 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q3355 := RankCircuits.Cash.Proof.node q451 q3341
                                       have q3356 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q451 q3341) q3354 (@RankCircuits.Cash.Proof.aj ℝ q7 q3355 q380)
                                       have q3357 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q3352 q3308) (RankCircuits.Cash.Proof.node q3355 q380)
                                       have q3358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3353 q3356 q3357
                                       have q3359 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q2315 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q3360 := @RankCircuits.Cash.Proof.right0 ℝ _ q3309 q855 q3263 RankCircuits.Cash.Proof.z q855 q3359 (@RankCircuits.Cash.Proof.azl ℝ q7 q855)
                                       have q3361 := @RankCircuits.Cash.Proof.right0 ℝ _ q3311 q3337 q3263 q855 (RankCircuits.Cash.Proof.node q855 q3337) q3360 (@RankCircuits.Cash.Proof.aj ℝ q7 q855 q3337)
                                       have q3362 := @RankCircuits.Cash.Proof.aj ℝ q7 q3280 (RankCircuits.Cash.Proof.node q855 q3337)
                                       have q3363 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q3361 q3362
                                       have q3364 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3358 q3363 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3366 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q3367 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q496 (⟨384, 0, 0⟩) (⟨0, 384, 0⟩) rfl
                                       have q3368 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q3369 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q515 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q3334
                                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q3366 q3367 q3368
                                       have q3370 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q544 (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) rfl
                                       have q3371 := @RankCircuits.Cash.Proof.both ℝ _ q797 q565 q3350 q3269 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q3369 q3370 q3368
                                       have q3372 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q580 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                       have q3373 := @RankCircuits.Cash.Proof.both ℝ _ q811 q602 q3352 q3308 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q3371 q3372 q3368
                                       have q3374 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q3292 q62
                                       have q3375 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q453 q3374 q62
                                       have q3376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3375 q2253 q62
                                       have q3377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3373 q3376 q3368
                                       have q3378 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q827 (@RankCircuits.Cash.Proof.azl ℝ q7 q1072)
                                       have q3379 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q662 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                       have q3380 := @RankCircuits.Cash.Proof.both ℝ _ q824 q671 q3278 q3270 q1072 RankCircuits.Cash.Proof.z q1072 q3378 q3379 (@RankCircuits.Cash.Proof.azr ℝ q7 q1072)
                                       have q3381 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q732 (⟨0, 192, 0⟩) (⟨192, 0, 0⟩) rfl
                                       have q3382 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q3381 (@RankCircuits.Cash.Proof.azl ℝ q7 q137)
                                       have q3383 := @RankCircuits.Cash.Proof.both ℝ _ q862 q757 q855 q3337 RankCircuits.Cash.Proof.z q137 q137 q853 q3382 (@RankCircuits.Cash.Proof.azl ℝ q7 q137)
                                       have q3384 := @RankCircuits.Cash.Proof.both ℝ _ q1057 q1058 q3280 (RankCircuits.Cash.Proof.node q855 q3337) q1072 q137 (RankCircuits.Cash.Proof.node q1072 q137) q3380 q3383
                                         (@RankCircuits.Cash.Proof.aj ℝ q7 q1072 q137)
                                       have q3385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3377 q3384 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q3388 := fun (q1 : (¬q2 ^ 450 + 1 / q4 + q2 ^ 450 ≤ 1 / q5 :)) => have q122 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q121
                                         (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q130 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q89 q129 (RankCircuits.Cash.L.packD _ _ q122) :);
                                         have q131 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q35 q88 q130 :); have q146 := (fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q9 q37) 6) =>
                                         have q56 := (@RankCircuits.Cash.L.posScaleD ℝ _ (RankCircuits.Cash.Proof.node q9 q37) q17 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) 6 q35 q55 q36 :);
                                         (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q23 q52 q134 q138 _ _ _ 7 q56 (RankCircuits.Cash.L.refute _ _ q83) q131 q144 (@Eq.refl Bool true) :) :);
                                         have q147 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q35 q55 (RankCircuits.Cash.L.refute _ _ q146) :); have q477 := (fun (q6 : RankCircuits.Cash.L.D q20 6) =>
                                         RankCircuits.Cash.L.Triangle.conflict _ _ _ _ _ _ _ _ _ _ _ q22 q23 q24 q25 q470 q472 q474 (@RankCircuits.Cash.Proof.ajs ℝ q7 q12 q9) q34 _ _ _ _ _ _ q147 (@RankCircuits.Cash.L.topD ℝ q7 q13)
                                         (@RankCircuits.Cash.L.topD ℝ q7 q9) q6 q475 (RankCircuits.Cash.L.refute _ _ q469) (@Eq.refl Bool true) :); have q478 := (@RankCircuits.Cash.L.unpackD ℝ q7 q20 RankCircuits.Cash.Proof.Kind.gt
                                         (RankCircuits.Cash.L.refute _ _ q477) :); have q3329 := (fun (q3315 : RankCircuits.Cash.L.D q143 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q23 q52 q134 q138 _ _ _ 6
                                         (@RankCircuits.Cash.L.posScaleD ℝ _ _ q17 _ 7 q35 q55 (@RankCircuits.Cash.L.topD ℝ _ _)) (RankCircuits.Cash.L.refute _ _ q3327) q131 (@RankCircuits.Cash.L.negD ℝ _ q143 _ 5 q141 q3315) rfl :);
                                         have q3330 := (RankCircuits.Cash.L.negD _ _ _ q141 (RankCircuits.Cash.L.refute _ _ q3329) :); have q3331 := (@RankCircuits.Cash.L.unpackD ℝ q7
                                         (RankCircuits.Cash.Proof.node q856 q137) RankCircuits.Cash.Proof.Kind.gt q3330 :); have q3340 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _
                                         (RankCircuits.Cash.Proof.heqMul _ _ _ q3055 q3336) q3331 q3339 :);
                                         have q3348 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q3314 q3340 q3347 :);
                                         have q3365 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q3288 q3348 q3364 :);
                                         have q3386 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1062 q3365 q3385 :);
                                         have q3387 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q478 q3386 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q300
                                         (@RankCircuits.Cash.Proof.both ℝ _ q15 q19 q1072 q137 _ _ _ q3246 q140 q62) q62) :); (RankCircuits.Cash.Proof.hfalse q3387 :)
                                       exact Classical.byContradiction q3388))
  apply sub_le_iff_le_add.mp
  have ge := c.down.lower
  have : 1/(p.A:ℝ)^35 * stake (scene f.t) ≤ 1/(p.A:ℝ)^30 := by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 : ℝ := Nat.cast (Stage.A p)
                                                                let q3 := q2 ^ 35
                                                                let q4 := stake (scene (t f))
                                                                let q5 := q2 ^ 30
                                                                let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                let q8 := q3⁻¹
                                                                let q9 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                                let q10 := RankCircuits.Cash.Proof.pre q8 1 q9
                                                                let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                                let q12 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps
                                                                let q13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                let q14 := RankCircuits.Cash.Proof.pre (Real.log q5⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                                let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                                let q16 := RankCircuits.Cash.Proof.node q13 q15
                                                                have q17 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q11
                                                                have q18 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
                                                                have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q18) rfl
                                                                have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q19
                                                                have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q18) rfl
                                                                have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q21
                                                                have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q18) rfl
                                                                have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                                have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q18) rfl
                                                                have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q25
                                                                have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q18) rfl
                                                                have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                                                                have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q18) rfl
                                                                have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q29
                                                                have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q18) rfl
                                                                have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
                                                                let q33 := q5⁻¹
                                                                have q34 := RankCircuits.Cash.Proof.invOther _ _ _ _ q32 q32 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q33)
                                                                have q35 := RankCircuits.Cash.L.linkGiven _ _ _ q34 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                                let q37 := RankCircuits.Cash.Proof.pre q33 1 RankCircuits.Cash.Proof.eps
                                                                let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                                                have q39 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q5)
                                                                have q41 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
                                                                have q42 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q41
                                                                have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q33) q42 (@RankCircuits.Cash.Proof.azr ℝ q7 q38)
                                                                let q48 := RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps
                                                                have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q50 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48)
                                                                have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q32 q49) q50
                                                                let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
                                                                let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
                                                                let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
                                                                let q61 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                                                                let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                                                                let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                                                have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q18) rfl
                                                                have q67 := RankCircuits.Cash.L.packD _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ q65 q19)
                                                                let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
                                                                have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q18) rfl
                                                                have q71 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q66)
                                                                let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 8 RankCircuits.Cash.Proof.eps)
                                                                have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 8 q18) rfl
                                                                have q75 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q70)
                                                                let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 16 RankCircuits.Cash.Proof.eps)
                                                                have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 16 1 q18) rfl
                                                                have q79 := @RankCircuits.Cash.Rules.natNonneg ℝ q7 (Stage.A p)
                                                                have q80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _
                                                                  (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q42 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q79
                                                                let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 17 RankCircuits.Cash.Proof.eps)
                                                                have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 17 17 q18) rfl
                                                                have q85 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q74)
                                                                have q87 := fun (q84 : RankCircuits.Cash.L.D q82 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q78 5 5 _ q85 (RankCircuits.Cash.L.packD _ _ q80) q84 rfl
                                                                let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 34 RankCircuits.Cash.Proof.eps)
                                                                have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 34 1 q18) rfl
                                                                have q92 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q3)
                                                                let q94 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
                                                                have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q96 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q8) q95
                                                                have q97 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q94)
                                                                have q98 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q96 q97
                                                                have q101 := RankCircuits.Cash.Proof.preL q8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q9)
                                                                have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
                                                                have q103 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)
                                                                  (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q41) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (@Stage.stake_rule p (scene (t f))))
                                                                have q106 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q5)
                                                                have q113 := RankCircuits.Cash.L.negD _ _ 5 q49 (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ q55 _ q31))
                                                                have q115 := fun (q111 : q5 < 0) => have q112 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q51 q111 :);
                                                                  have q114 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q112) q113 :); (RankCircuits.Cash.L.botD _ q114 :)
                                                                have q116 := fun (q105 : RankCircuits.Cash.L.D q38 2) => have q110 := (fun (q107 : 0 ≤ q33) =>
                                                                  have q108 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 q107 :); have q109 := (RankCircuits.Cash.L.intersect _ 5 _
                                                                  (RankCircuits.Cash.L.packD _ _ q108) q105 :); (RankCircuits.Cash.L.botD _ q109 :) :); (Or.elim q106 q110 q115 :)
                                                                have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q94) (@Eq.refl Bool true)
                                                                have q118 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94)
                                                                  (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94) (@RankCircuits.Cash.Proof.normOne ℝ q7) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q8) q117
                                                                have q119 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 q3) q118
                                                                let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                have q121 := @RankCircuits.Cash.Proof.normMul ℝ _ (1 / q3) q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94) q120 q11 q119 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q102
                                                                have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q37) (@Eq.refl Bool true)
                                                                have q123 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q33 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q38 q38 (@RankCircuits.Cash.Proof.normOne ℝ q7)
                                                                  (@RankCircuits.Cash.Proof.normAtom ℝ q7 q33) q122
                                                                have q124 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 q5) q123
                                                                have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q126 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q5) q38 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37) q124 q125
                                                                have q127 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q121 q126 (@RankCircuits.Cash.Proof.ajs ℝ _ q11 _)
                                                                have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q131 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37) q11 q38 (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 1, 0⟩ q10) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q129 q130 q41
                                                                have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q134 := @RankCircuits.Cash.Proof.both ℝ _ q38 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 1, 0⟩ q37) q11 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q125 q133 q41
                                                                have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q66
                                                                have q144 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q143 q70
                                                                have q145 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q144 q74
                                                                have q146 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q78
                                                                have q147 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q146 q83
                                                                have q148 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q90
                                                                have q149 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q148 q42 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                                                let q167 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
                                                                have q190 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
                                                                have q191 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q193 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                                                have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q192 q193
                                                                have q195 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q191 q194)
                                                                have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                have q197 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q197 rfl
                                                                have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q196 q198 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                have q200 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q190 q199 q195
                                                                have q201 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q200
                                                                have q202 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2402265100367121, 0, 49999999⟩) rfl
                                                                have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) q18 rfl
                                                                have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) q197 rfl
                                                                have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                have q206 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q201 q202 q205
                                                                have q207 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q63
                                                                have q208 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q61
                                                                let q209 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q63) 1 RankCircuits.Cash.Proof.eps
                                                                have q210 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q209 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q209 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                let q212 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q61) 1 RankCircuits.Cash.Proof.eps
                                                                let q213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q212
                                                                have q214 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q211 (@RankCircuits.Cash.Proof.azr ℝ q7 q213)
                                                                have q215 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q207 q208 q23 q210 q214
                                                                have q216 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q215)
                                                                have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q212) (@Eq.refl Bool true)
                                                                have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q209) (@Eq.refl Bool true)
                                                                have q219 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q212) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q209)
                                                                have q220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q218 q219
                                                                let q222 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q77) 1 RankCircuits.Cash.Proof.eps
                                                                let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q222
                                                                let q224 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q82) 1 RankCircuits.Cash.Proof.eps
                                                                let q225 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q168) 1 RankCircuits.Cash.Proof.eps
                                                                let q226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225
                                                                let q227 := RankCircuits.Cash.Proof.node q223 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q224) q226)
                                                                have q228 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q77
                                                                have q229 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q168
                                                                have q230 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q82
                                                                have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q222 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                let q233 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q224
                                                                have q234 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.azr ℝ q7 q233)
                                                                have q235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q231 q234 (@RankCircuits.Cash.Proof.azl ℝ q7 q233)
                                                                have q236 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q228 q229 q230 q78 (@RankCircuits.Cash.Proof.aj ℝ q7 q223 q226) q235
                                                                have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q222 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q241 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q239 q240 q41
                                                                have q242 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q238 q241 q41
                                                                have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q222) (@Eq.refl Bool true)
                                                                have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q224) rfl
                                                                have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q225) rfl
                                                                have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                have q250 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q222) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q224)
                                                                  (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q225))
                                                                have q251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q249 q250
                                                                have q252 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q73
                                                                let q253 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q73) 1 RankCircuits.Cash.Proof.eps
                                                                have q254 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q253 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q253 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q256 := @RankCircuits.Cash.Proof.left1 ℝ _ q223 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q253) (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ q253) RankCircuits.Cash.Proof.z q223 q255 (@RankCircuits.Cash.Proof.azr ℝ q7 q223)
                                                                have q257 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q252 q228 q74 q254 q256
                                                                have q258 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q257)
                                                                have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q222) rfl
                                                                have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q253) (@Eq.refl Bool true)
                                                                have q261 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q222) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q253)
                                                                have q262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q260 q261
                                                                have q267 := @RankCircuits.Cash.L.linkOne ℝ q7 RankCircuits.Cash.L.Rules.realLaw
                                                                have q268 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q269 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q168 (RankCircuits.Cash.Proof.leaf
                                                                  ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q168 q268 (@RankCircuits.Cash.Proof.azl ℝ q7 q168)
                                                                have q270 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl
                                                                have q273 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q274 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q273
                                                                have q275 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167)
                                                                have q276 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q274 q275
                                                                have q281 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q282 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q281
                                                                have q283 := @RankCircuits.Cash.Proof.ajs ℝ q7 q168 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                have q284 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q282 q283
                                                                have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q286 q41
                                                                have q296 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨5, 0, 0⟩) rfl
                                                                have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q225) rfl
                                                                have q299 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q5))
                                                                have q300 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q5)
                                                                let q301 := RankCircuits.Cash.Proof.pre (Real.log q5) 1 RankCircuits.Cash.Proof.eps
                                                                have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q303 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q304 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q303
                                                                let q305 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q301
                                                                have q306 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q300 q302) q304 (@RankCircuits.Cash.Proof.ajs ℝ q7 q305 q15)
                                                                have q307 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q306 q299
                                                                have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q310 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q308 q309 q41
                                                                have q311 := RankCircuits.Cash.L.negD _ _ 4 q310 (RankCircuits.Cash.L.packD _ _ q307)
                                                                let q312 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                                let q313 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301
                                                                have q314 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q312 q313) RankCircuits.Cash.Proof.Kind.eq q311
                                                                have q315 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl
                                                                have q316 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q89
                                                                have q317 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q224 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q318 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q224 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                let q319 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q89) 1 RankCircuits.Cash.Proof.eps
                                                                let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q319
                                                                have q321 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q318 (@RankCircuits.Cash.Proof.azl ℝ q7 q320)
                                                                have q322 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q230 q316 q83 q317 q321
                                                                have q323 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q319 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q318 q323 q41
                                                                have q325 := RankCircuits.Cash.L.negD _ _ 4 q324 (RankCircuits.Cash.L.packD _ _ q322)
                                                                have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q224) rfl
                                                                have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q319) rfl
                                                                have q328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q326 q327 (@RankCircuits.Cash.Proof.aj ℝ _ q233 _)
                                                                have q329 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q328 q325
                                                                have q330 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q233 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q319)) RankCircuits.Cash.Proof.Kind.eq q329
                                                                have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q224) rfl
                                                                have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q319) rfl
                                                                have q333 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q331 q332 (@RankCircuits.Cash.Proof.aj ℝ _ _ q320)
                                                                have q334 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q314 (RankCircuits.Cash.Proof.heqMul _ _ _ q330 q333) (@RankCircuits.Cash.Proof.both ℝ _ q312 q313 _ q320 _ _ _
                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ q312 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q313 q320) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                let q337 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
                                                                let q338 := RankCircuits.Cash.Proof.node q213 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q337) q226)
                                                                have q339 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q59
                                                                have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q337
                                                                have q342 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.azr ℝ q7 q341)
                                                                have q343 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q340 q342 (@RankCircuits.Cash.Proof.azl ℝ q7 q341)
                                                                have q344 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q208 q229 q339 q25 (@RankCircuits.Cash.Proof.aj ℝ q7 q213 q226) q343
                                                                have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q337 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q347 q240 q41
                                                                have q349 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q346 q348 q41
                                                                have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q212) rfl
                                                                have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q337) rfl
                                                                have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q225) rfl
                                                                have q356 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q355 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                let q357 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q212
                                                                let q358 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q337
                                                                have q359 := @RankCircuits.Cash.Proof.aj ℝ q7 q357 (RankCircuits.Cash.Proof.node q358 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q225))
                                                                have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q353 q356 q359
                                                                have q361 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q69
                                                                let q362 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q69) 1 RankCircuits.Cash.Proof.eps
                                                                have q363 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q362 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q364 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q362 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q365 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q253)
                                                                have q366 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q364 q365
                                                                have q367 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q361 q252 q70 q363 q366
                                                                have q368 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q367)
                                                                have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q253) rfl
                                                                have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q362) (@Eq.refl Bool true)
                                                                let q371 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q253
                                                                let q372 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q362
                                                                have q373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q369 q370 (@RankCircuits.Cash.Proof.aj ℝ q7 q371 q372)
                                                                let q375 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q209
                                                                let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q225
                                                                let q377 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps
                                                                let q378 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q375 q376) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q377)
                                                                have q379 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q65
                                                                let q380 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q377
                                                                have q381 := @RankCircuits.Cash.Proof.left1 ℝ _ q375 q376 q226 RankCircuits.Cash.Proof.z q375 q232 (@RankCircuits.Cash.Proof.azr ℝ q7 q375)
                                                                have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q377 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q383 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q375 q376) (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 1, 0⟩ q377) q226 q380 q375 RankCircuits.Cash.Proof.z q375 q381 q382 (@RankCircuits.Cash.Proof.azr ℝ q7 q375)
                                                                have q384 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q379 q229 q207 q21 (@RankCircuits.Cash.Proof.ajs ℝ q7 q380 q226) q383
                                                                have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q377) rfl
                                                                have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q209) rfl
                                                                have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q225) rfl
                                                                let q392 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q209
                                                                let q393 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q225
                                                                have q394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q390 q391 (@RankCircuits.Cash.Proof.aj ℝ q7 q392 q393)
                                                                let q395 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q377
                                                                have q396 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q392 q393) q395
                                                                have q397 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q394 q389 q396
                                                                let q398 := RankCircuits.Cash.Proof.node q372 q392
                                                                have q399 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q372 q392) (@RankCircuits.Cash.Proof.aj ℝ q7 q398 q393)
                                                                let q400 := RankCircuits.Cash.Proof.node q398 q393
                                                                have q401 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q399 (@RankCircuits.Cash.Proof.aj ℝ q7 q371 q400)
                                                                have q402 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q371 q400) q395
                                                                have q403 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q401 q402
                                                                have q405 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q225 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q225 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q407 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q225) q380 (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ q225) RankCircuits.Cash.Proof.z q380 q406 (@RankCircuits.Cash.Proof.azl ℝ q7 q380)
                                                                have q408 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q229 q379 q19 q405 q407
                                                                have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q377 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q410 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q406 q409 q41
                                                                have q411 := RankCircuits.Cash.L.negD _ _ 4 q410 (RankCircuits.Cash.L.packD _ _ q408)
                                                                have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q225) rfl
                                                                have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q377) rfl
                                                                have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q412 q413 (@RankCircuits.Cash.Proof.aj ℝ _ q226 _)
                                                                have q415 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q414 q411
                                                                have q416 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q226 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q377)) RankCircuits.Cash.Proof.Kind.eq q415
                                                                have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q225) rfl
                                                                have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q377) rfl
                                                                have q419 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q417 q418 (@RankCircuits.Cash.Proof.aj ℝ _ _ q395)
                                                                have q420 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q377 (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨16, 0, 0⟩) rfl
                                                                have q421 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q225 (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                let q422 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q225
                                                                have q423 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q421 (@RankCircuits.Cash.Proof.aj ℝ q7 q398 q422)
                                                                let q424 := RankCircuits.Cash.Proof.node q398 q422
                                                                have q425 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q423 (@RankCircuits.Cash.Proof.aj ℝ q7 q371 q424)
                                                                let q426 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q377
                                                                have q427 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q371 q424) q426
                                                                have q428 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q425 q420 q427
                                                                have q430 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q225 (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                let q431 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q225
                                                                have q432 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q430 (@RankCircuits.Cash.Proof.aj ℝ q7 q398 q431)
                                                                let q433 := RankCircuits.Cash.Proof.node q398 q431
                                                                have q434 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q432 (@RankCircuits.Cash.Proof.aj ℝ q7 q358 q433)
                                                                let q435 := RankCircuits.Cash.Proof.node q357 q371
                                                                let q436 := RankCircuits.Cash.Proof.node q358 q433
                                                                have q437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q357 q371) q434 (@RankCircuits.Cash.Proof.aj ℝ q7 q435 q436)
                                                                have q438 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q435 q436) q426
                                                                have q439 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q437 q438
                                                                have q441 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q225 (⟨5, 0, 0⟩) (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                let q442 := RankCircuits.Cash.Proof.node q398 q226
                                                                have q443 := @RankCircuits.Cash.Proof.right1 ℝ _ q398 q431 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ q225) q226 q442 q441 (@RankCircuits.Cash.Proof.aj ℝ q7 q398 q226)
                                                                have q444 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q443 (@RankCircuits.Cash.Proof.aj ℝ q7 q358 q442)
                                                                let q445 := RankCircuits.Cash.Proof.node q312 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q224)
                                                                let q446 := RankCircuits.Cash.Proof.node q358 q442
                                                                have q447 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q444 (@RankCircuits.Cash.Proof.aj ℝ q7 q445 q446)
                                                                let q448 := RankCircuits.Cash.Proof.node q445 q446
                                                                have q449 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q447 (@RankCircuits.Cash.Proof.aj ℝ q7 q435 q448)
                                                                let q450 := RankCircuits.Cash.Proof.node q313 q426
                                                                have q451 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q7 q313 q426) (@RankCircuits.Cash.Proof.aj ℝ q7 q320 q450)
                                                                have q452 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q435 q448) (RankCircuits.Cash.Proof.node q320 q450)
                                                                have q453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q449 q451 q452
                                                                have q455 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q225 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q456 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q209 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                have q457 := @RankCircuits.Cash.Proof.right1 ℝ _ q372 q392 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q209) RankCircuits.Cash.Proof.z q372 q456
                                                                  (@RankCircuits.Cash.Proof.azr ℝ q7 q372)
                                                                have q458 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q457 q455 (@RankCircuits.Cash.Proof.aj ℝ q7 q372 q376)
                                                                let q459 := RankCircuits.Cash.Proof.node q372 q376
                                                                have q460 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q458 (@RankCircuits.Cash.Proof.aj ℝ q7 q358 q459)
                                                                have q461 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q224 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                have q462 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q461 (@RankCircuits.Cash.Proof.azr ℝ q7 q312)
                                                                let q463 := RankCircuits.Cash.Proof.node q358 q459
                                                                have q464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q462 q460 (@RankCircuits.Cash.Proof.aj ℝ q7 q312 q463)
                                                                have q465 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ RankCircuits.Cash.Proof.eps)
                                                                have q466 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q212 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                have q467 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q253 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                have q468 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q212) (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 4, 0⟩ q253) q357 q371 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q466 q467 q41
                                                                have q469 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q468 q465
                                                                let q470 := RankCircuits.Cash.Proof.node q312 q463
                                                                have q471 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ RankCircuits.Cash.Proof.eps) q470
                                                                have q472 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q469 q464 q471
                                                                have q473 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 69314718, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q320
                                                                let q474 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 69314718, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q320
                                                                have q475 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q473 (@RankCircuits.Cash.Proof.aj ℝ q7 q474 q450)
                                                                have q476 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ RankCircuits.Cash.Proof.eps) q470)
                                                                  (RankCircuits.Cash.Proof.node q474 q450)
                                                                have q477 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q472 q475 q476
                                                                have q479 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
                                                                have q480 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                have q481 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                have q482 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q480 q481
                                                                have q483 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q191 q482)
                                                                have q484 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q485 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q480 q484 q41
                                                                have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q197 rfl
                                                                have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 q487 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                have q489 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q479 q488 (RankCircuits.Cash.L.negD _ _ 1 q485 q483)
                                                                have q490 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                have q491 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q490 q41
                                                                have q492 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                  ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q491 q489)
                                                                have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) q18 rfl
                                                                have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) q197 rfl
                                                                have q495 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q493 q494 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                have q496 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q492 q202 q495
                                                                let q498 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
                                                                let q499 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q498
                                                                let q500 := RankCircuits.Cash.Proof.node q226 (RankCircuits.Cash.Proof.node q320 q499)
                                                                have q501 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q3)
                                                                have q502 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q319 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                let q503 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q498
                                                                have q504 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q502 (@RankCircuits.Cash.Proof.azl ℝ q7 q503)
                                                                have q505 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q232 q504 (@RankCircuits.Cash.Proof.azl ℝ q7 q503)
                                                                have q506 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q316 q229 (RankCircuits.Cash.L.linkGiven _ _ _ q148 q501) q90 (@RankCircuits.Cash.Proof.ajs ℝ q7 q320 q226) q505
                                                                have q507 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q498 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q508 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q323 q507 q41
                                                                have q509 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q240 q508 q41
                                                                have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q225) rfl
                                                                have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q319) rfl
                                                                have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q498) rfl
                                                                have q516 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q514 q515 (@RankCircuits.Cash.Proof.aj ℝ _ _ q503)
                                                                let q517 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q319
                                                                have q518 := @RankCircuits.Cash.Proof.aj ℝ q7 q376 (RankCircuits.Cash.Proof.node q517 q503)
                                                                have q519 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q513 q516 q518
                                                                let q522 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q120) 1 RankCircuits.Cash.Proof.eps
                                                                let q523 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q522
                                                                have q524 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q120
                                                                have q525 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                have q526 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q525 (@RankCircuits.Cash.Proof.azl ℝ q7 q120)
                                                                have q530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q18 rfl
                                                                have q531 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                have q532 := RankCircuits.Cash.L.posScaleD _ _ _ _ q315 q530 q531
                                                                have q533 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl
                                                                have q534 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                have q536 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q535
                                                                have q537 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q536 q530
                                                                have q538 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 2) q537
                                                                have q539 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q540 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q539
                                                                have q541 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                                have q542 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q538 q540 q541
                                                                have q543 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q542 (And.right (@Stage.stake_rule p (scene (t f))))
                                                                have q544 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q9) rfl
                                                                have q546 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q544 q545 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                have q547 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q533 q546 (RankCircuits.Cash.L.packD _ _ q543)
                                                                have q548 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q548 q41
                                                                have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q18 rfl
                                                                have q551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q9) rfl
                                                                have q552 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q120
                                                                have q553 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q550 q551 q552
                                                                have q554 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q315 q553 (RankCircuits.Cash.L.negD _ _ _ q549 q547)
                                                                have q557 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q522 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q484 q557 q41
                                                                let q560 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q522
                                                                let q563 := RankCircuits.Cash.Proof.pre (Real.log q3⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                                let q564 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q563
                                                                let q565 := RankCircuits.Cash.Proof.node q13 (RankCircuits.Cash.Proof.node q560 q564)
                                                                have q566 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _ q148 q148 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q8))
                                                                  (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                                let q567 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q563
                                                                have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q522 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q569 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q563 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q570 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q568 q569 q41
                                                                have q571 := @RankCircuits.Cash.Proof.left1 ℝ _ q13 (RankCircuits.Cash.Proof.node q560 q564) (RankCircuits.Cash.Proof.node q523 q567) RankCircuits.Cash.Proof.z q13 q570
                                                                  (@RankCircuits.Cash.Proof.azr ℝ q7 q13)
                                                                have q572 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q566 q524 q17 q102 (@RankCircuits.Cash.Proof.ajs ℝ q7 q567 q523) q571
                                                                have q577 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q12) (@Eq.refl Bool true)
                                                                have q578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q522) rfl
                                                                have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q563) rfl
                                                                have q580 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q578 q579 (@RankCircuits.Cash.Proof.aj ℝ q7 q523 q567)
                                                                let q581 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                                have q582 := @RankCircuits.Cash.Proof.aj ℝ q7 q581 (RankCircuits.Cash.Proof.node q523 q567)
                                                                have q583 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q577 q580 q582
                                                                have q584 := @RankCircuits.Cash.Proof.right0 ℝ _ q523 q567 q560 RankCircuits.Cash.Proof.z q567 q568 (@RankCircuits.Cash.Proof.azl ℝ q7 q567)
                                                                have q585 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q567
                                                                have q586 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q584 q585
                                                                have q587 := @RankCircuits.Cash.Proof.aj ℝ q7 q581 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q567)
                                                                have q588 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q586 q587
                                                                have q590 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q569 q507 q41
                                                                have q591 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q3))
                                                                have q592 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q498 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q593 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q563 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q594 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q593
                                                                have q595 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q501 q592) q594 (@RankCircuits.Cash.Proof.ajs ℝ q7 q499 q564)
                                                                have q596 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q595 q591
                                                                have q597 := RankCircuits.Cash.L.negD _ _ 4 q590 (RankCircuits.Cash.L.packD _ _ q596)
                                                                have q598 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q567 q503) RankCircuits.Cash.Proof.Kind.eq q597
                                                                have q599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q563) rfl
                                                                have q600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q498) rfl
                                                                have q601 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q599 q600 (@RankCircuits.Cash.Proof.aj ℝ q7 q564 q499)
                                                                have q602 := @RankCircuits.Cash.Proof.right0 ℝ _ q564 q499 q567 RankCircuits.Cash.Proof.z q499 q593 (@RankCircuits.Cash.Proof.azl ℝ q7 q499)
                                                                have q603 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q499
                                                                have q604 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q602 q603
                                                                have q605 := @RankCircuits.Cash.Proof.aj ℝ q7 q581 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q499)
                                                                have q606 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q604 q605
                                                                let q608 := RankCircuits.Cash.Proof.node q581 q376
                                                                have q609 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ RankCircuits.Cash.Proof.eps) q608
                                                                have q610 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q376 q581) q609
                                                                have q611 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨69314719, 0, 0⟩) (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) rfl
                                                                have q612 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨69314718, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q517
                                                                have q613 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q611 q612
                                                                let q614 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨69314718, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q517
                                                                have q615 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q613 q592 (@RankCircuits.Cash.Proof.azr ℝ q7 q614)
                                                                have q616 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                  ⟨0, 2402265100367121, 49999999⟩ RankCircuits.Cash.Proof.eps) q608) q614
                                                                have q617 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q610 q615 q616
                                                                have q619 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q57
                                                                have q620 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q337 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q621 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q337 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                let q622 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q57) 1 RankCircuits.Cash.Proof.eps
                                                                let q623 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q622
                                                                have q624 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q621 (@RankCircuits.Cash.Proof.azl ℝ q7 q623)
                                                                have q625 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q339 q619 q27 q620 q624
                                                                have q626 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q622 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q621 q626 q41
                                                                have q628 := RankCircuits.Cash.L.negD _ _ 4 q627 (RankCircuits.Cash.L.packD _ _ q625)
                                                                have q629 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q337) rfl
                                                                have q630 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q622) rfl
                                                                have q631 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q629 q630 (@RankCircuits.Cash.Proof.aj ℝ _ q341 _)
                                                                have q632 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q631 q628
                                                                have q633 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q341 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q622)) RankCircuits.Cash.Proof.Kind.eq q632
                                                                have q634 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q337) rfl
                                                                have q635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q622) rfl
                                                                have q636 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q634 q635 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                let q638 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q55) 1 RankCircuits.Cash.Proof.eps
                                                                let q639 := RankCircuits.Cash.Proof.node q226 (RankCircuits.Cash.Proof.node q623 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q638))
                                                                have q640 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q55
                                                                have q641 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q622 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                let q642 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q638
                                                                have q643 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q641 (@RankCircuits.Cash.Proof.azl ℝ q7 q642)
                                                                have q644 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q232 q643 (@RankCircuits.Cash.Proof.azl ℝ q7 q642)
                                                                have q645 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q619 q229 q640 q29 (@RankCircuits.Cash.Proof.ajs ℝ q7 q623 q226) q644
                                                                have q647 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q638 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                have q648 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q647 q41
                                                                have q649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q240 q648 q41
                                                                have q653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q225) rfl
                                                                have q654 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q622) rfl
                                                                have q655 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q638) rfl
                                                                have q656 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q654 q655 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                have q657 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q225) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q622)
                                                                  (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q638))
                                                                have q658 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q653 q656 q657
                                                                have q660 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q638 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q661 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q638 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q662 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q638) q313 (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ q638) RankCircuits.Cash.Proof.z q313 q661 (@RankCircuits.Cash.Proof.azl ℝ q7 q313)
                                                                have q663 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q640 (RankCircuits.Cash.L.linkGiven _ _ _ q32 q300) q31 q660 q662
                                                                have q664 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q661 q302 q41
                                                                have q665 := RankCircuits.Cash.L.negD _ _ 4 q664 (RankCircuits.Cash.L.packD _ _ q663)
                                                                have q666 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q638) rfl
                                                                have q667 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q301) rfl
                                                                have q668 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q666 q667 (@RankCircuits.Cash.Proof.aj ℝ _ q642 _)
                                                                have q669 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q315 q668 q665
                                                                have q670 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q642 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q301)) RankCircuits.Cash.Proof.Kind.eq q669
                                                                have q671 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q638) rfl
                                                                have q672 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q301) rfl
                                                                have q673 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q671 q672 (@RankCircuits.Cash.Proof.aj ℝ _ _ q305)
                                                                have q675 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q676 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                have q677 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q362)
                                                                have q678 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q676 q677
                                                                have q679 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q379 q361 q66 q675 q678
                                                                have q680 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q679)
                                                                have q681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q362) rfl
                                                                have q682 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q377) rfl
                                                                let q683 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q362
                                                                let q684 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q377
                                                                have q685 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q681 q682 (@RankCircuits.Cash.Proof.aj ℝ q7 q683 q684)
                                                                have q687 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q225 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                let q688 := RankCircuits.Cash.Proof.node q683 q226
                                                                have q689 := @RankCircuits.Cash.Proof.right1 ℝ _ q683 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q225) q376 q226 q688 q687 (@RankCircuits.Cash.Proof.aj ℝ q7 q683 q226)
                                                                let q690 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q337
                                                                have q691 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q689 (@RankCircuits.Cash.Proof.aj ℝ q7 q690 q688)
                                                                let q692 := RankCircuits.Cash.Proof.node q690 q688
                                                                have q693 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q691 (@RankCircuits.Cash.Proof.aj ℝ q7 q581 q692)
                                                                let q694 := RankCircuits.Cash.Proof.node q581 q692
                                                                have q695 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ RankCircuits.Cash.Proof.eps) q694
                                                                have q696 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q693 q695
                                                                let q697 := RankCircuits.Cash.Proof.node q305 q684
                                                                have q698 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ RankCircuits.Cash.Proof.eps) q694)
                                                                  (RankCircuits.Cash.Proof.node q614 q697)
                                                                have q699 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q696 (@RankCircuits.Cash.Proof.aj ℝ q7 q614 q697) q698
                                                                have q701 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) rfl
                                                                have q702 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q337 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                have q703 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q362 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                have q704 := @RankCircuits.Cash.Proof.both ℝ _ q372 q376 q683 q226 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q703 q232 q41
                                                                have q705 := @RankCircuits.Cash.Proof.both ℝ _ q358 q459 q690 q688 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q702 q704 q41
                                                                have q706 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.node q581 q312)
                                                                have q707 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q312 q581) q705 q706
                                                                have q708 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q701 q707 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                                have q709 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q377 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                                have q710 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q302 q709 q41
                                                                have q711 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 69314718, 0⟩) (⟨69314718, 0, 0⟩) rfl
                                                                have q712 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q711 q323 q41
                                                                have q713 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q712 q710 q41
                                                                have q714 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ RankCircuits.Cash.Proof.eps) q470)
                                                                  (RankCircuits.Cash.Proof.node q474 q450) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ RankCircuits.Cash.Proof.eps) q694)
                                                                  (RankCircuits.Cash.Proof.node q614 q697) (RankCircuits.Cash.Proof.node q581 q312) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.node q581 q312) q708 q713 q706
                                                                have q716 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q717 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q716 q308 q41
                                                                have q719 := fun (q1 : ¬1 / q3 * q4 ≤ 1 / q5) => have q128 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q127
                                                                  (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q132 := (RankCircuits.Cash.L.negD _ _ 1 q131 (RankCircuits.Cash.L.packD _ _ q128) :); have q136 := (fun
                                                                  (q104 : RankCircuits.Cash.L.D q11 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q17 q35 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q11 q38 _ q11
                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q11)) (@RankCircuits.Cash.Proof.left1 ℝ _ q13 q15 _ _ q13
                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q13)) _ _ 1 _ q104 (RankCircuits.Cash.L.refute _ _ q116)
                                                                  (RankCircuits.Cash.L.negD _ _ 2 q134 q132) (@RankCircuits.Cash.L.topD ℝ q7 q16) rfl :); have q138 := (fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf
                                                                  ⟨1, 0, 0⟩ q94) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ 5 _ q100 (RankCircuits.Cash.L.packD _ _ q103) (RankCircuits.Cash.L.refute _ _ q136) rfl :);
                                                                  have q139 := (RankCircuits.Cash.L.negD _ _ _ q95 (RankCircuits.Cash.L.refute _ _ q138) :); have q141 := (fun (q93 : q8 ≤ 0) =>
                                                                  have q99 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q98 q93 :); have q140 := (RankCircuits.Cash.L.intersect _ 5 2
                                                                  (RankCircuits.Cash.L.packD _ _ q99) q139 :); (RankCircuits.Cash.L.botD _ q140 :) :); have q153 := (fun (q91 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                  (RankCircuits.Cash.Proof.pre q2 35 RankCircuits.Cash.Proof.eps)) 6) => have q152 := (fun (q142 : 0 < q3) =>
                                                                  have q150 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q149 q142 :); have q151 := (RankCircuits.Cash.L.intersect _ 1 _
                                                                  (RankCircuits.Cash.L.packD _ _ q150) q91 :); (RankCircuits.Cash.L.botD _ q151 :) :); (Or.elim (And.left q92) q141 q152 :) :); have q155 := (fun
                                                                  (q88 : RankCircuits.Cash.L.D q89 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q90 _ 5 _ q88 (RankCircuits.Cash.L.packD _ _ q80)
                                                                  (RankCircuits.Cash.L.refute _ _ q153) rfl :); have q157 := (fun (q81 : RankCircuits.Cash.L.D q82 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q83 _ _ _ q81
                                                                  (RankCircuits.Cash.L.refute _ _ q87) (RankCircuits.Cash.L.refute _ _ q155) rfl :); have q159 := (fun (q76 : RankCircuits.Cash.L.D q77 6) =>
                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q78 _ 5 _ q76 (RankCircuits.Cash.L.packD _ _ q80) (RankCircuits.Cash.L.refute _ _ q157) rfl :); have q161 := (fun
                                                                  (q72 : RankCircuits.Cash.L.D q73 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ 5 _ q72 q75 (RankCircuits.Cash.L.refute _ _ q159) rfl :); have q163 := (fun
                                                                  (q68 : RankCircuits.Cash.L.D q69 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ 5 _ q68 q71 (RankCircuits.Cash.L.refute _ _ q161) rfl :); have q165 := (fun
                                                                  (q64 : RankCircuits.Cash.L.D q65 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q66 _ 5 _ q64 q67 (RankCircuits.Cash.L.refute _ _ q163) rfl :); have q170 := (fun
                                                                  (q166 : RankCircuits.Cash.L.D q168 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ 5 _ q166 (RankCircuits.Cash.L.packD _ _ q80)
                                                                  (RankCircuits.Cash.L.refute _ _ q165) rfl :); have q172 := (fun (q62 : RankCircuits.Cash.L.D q63 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _
                                                                  (RankCircuits.Cash.L.refute _ _ q165) (RankCircuits.Cash.L.refute _ _ q170) q62 rfl :); have q174 := (fun (q60 : RankCircuits.Cash.L.D q61 6) =>
                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q172) (RankCircuits.Cash.L.refute _ _ q172) q60 rfl :); have q176 := (fun
                                                                  (q58 : RankCircuits.Cash.L.D q59 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q174)
                                                                  (RankCircuits.Cash.L.refute _ _ q170) q58 rfl :); have q178 := (fun (q56 : RankCircuits.Cash.L.D q57 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _
                                                                  (RankCircuits.Cash.L.refute _ _ q176) (RankCircuits.Cash.L.refute _ _ q176) q56 rfl :); have q180 := (fun (q54 : RankCircuits.Cash.L.D q55 6) =>
                                                                  RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q178) (RankCircuits.Cash.L.refute _ _ q170) q54 rfl :); have q182 := (fun
                                                                  (q53 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q180)
                                                                  (RankCircuits.Cash.L.refute _ _ q180) q53 rfl :); have q183 := (RankCircuits.Cash.L.negD _ _ _ q49 (RankCircuits.Cash.L.refute _ _ q182) :); have q185 := (fun
                                                                  (q47 : q5 ≤ 0) => have q52 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 q47 :); have q184 := (RankCircuits.Cash.L.intersect _ 5 2
                                                                  (RankCircuits.Cash.L.packD _ _ q52) q183 :); (RankCircuits.Cash.L.botD _ q184 :) :); have q186 := (fun (q36 : RankCircuits.Cash.L.D q38 6) => have q46 := (fun
                                                                  (q40 : 0 < q33) => have q44 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 q40 :); have q45 := (RankCircuits.Cash.L.intersect _ 1 _
                                                                  (RankCircuits.Cash.L.packD _ _ q44) q36 :); (RankCircuits.Cash.L.botD _ q45 :) :); (Or.elim (And.left (And.right q39)) q46 q185 :) :); have q188 := (fun
                                                                  (q6 : RankCircuits.Cash.L.D q16 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q17 q35 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q11 _ _ q11
                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q11)) (@RankCircuits.Cash.Proof.left1 ℝ _ q13 q15 _ _ q13
                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q13)) _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q7 q11) (RankCircuits.Cash.L.refute _ _ q186)
                                                                  (RankCircuits.Cash.L.negD _ _ 2 q134 q132) q6 rfl :); have q189 := (@RankCircuits.Cash.L.unpackD ℝ q7 q16 RankCircuits.Cash.Proof.Kind.gt
                                                                  (RankCircuits.Cash.L.refute _ _ q188) :); have q237 := (@RankCircuits.Cash.L.weaken ℝ _ q82 1 3 rfl (RankCircuits.Cash.L.refute _ _ q157) :); have q244 := (fun
                                                                  (q221 : RankCircuits.Cash.L.D q227 3) => RankCircuits.Cash.L.orClash _ _ _ _ q236 q237 (RankCircuits.Cash.L.negD _ _ _ q242 q221) :);
                                                                  have q245 := (@RankCircuits.Cash.L.unpackD ℝ q7 q227 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q244) :);
                                                                  have q263 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q245 q251) (RankCircuits.Cash.Proof.heqMul _ _ _ q258 q262)
                                                                  (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q222 _ _ (@Eq.refl Bool true))
                                                                  (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q264 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q216 q220) q263 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                  (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                  have q265 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q206 q264 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                  (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                  have q279 := (fun (q272 : q2 = 0) => have q277 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q276 q272 :);
                                                                  have q278 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q277) (@RankCircuits.Cash.L.negD ℝ _ q168 _ 3 q273 (@RankCircuits.Cash.L.weaken ℝ _ q168 1 3
                                                                  (@Eq.refl Bool true) (RankCircuits.Cash.L.refute _ _ q170))) :); (RankCircuits.Cash.L.botD _ q278 :) :); have q291 := (fun (q271 : RankCircuits.Cash.L.D
                                                                  (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167)) 1) => have q289 := (fun
                                                                  (q280 : 1 ≤ q2) => have q285 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q284 q280 :); have q288 := (RankCircuits.Cash.L.intersect _ 5 2
                                                                  (RankCircuits.Cash.L.packD _ _ q285) (RankCircuits.Cash.L.negD _ _ _ q287 q271) :); (RankCircuits.Cash.L.botD _ q288 :) :); (Or.elim (RankCircuits.Cash.L.Rules.natGap
                                                                  (Stage.A p)) q279 q289 :) :); have q292 := (RankCircuits.Cash.L.negD _ _ _ q287 (RankCircuits.Cash.L.refute _ _ q291) :); have q294 := (fun
                                                                  (q266 : RankCircuits.Cash.L.D q226 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q229 q267 q269 (@RankCircuits.Cash.Proof.azr ℝ q7 q226) _ 1 5 _
                                                                  (@RankCircuits.Cash.L.topD ℝ q7 q168) (RankCircuits.Cash.L.packD _ _ q270) q292 q266 (@Eq.refl Bool true) :);
                                                                  have q295 := (@RankCircuits.Cash.L.unpackD ℝ q7 q226 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q294) :);
                                                                  have q298 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q295 q296 q297 :);
                                                                  have q335 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q298 q334 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q345 := (@RankCircuits.Cash.L.weaken ℝ _ q59 1 3 rfl
                                                                  (RankCircuits.Cash.L.refute _ _ q176) :); have q351 := (fun (q336 : RankCircuits.Cash.L.D q338 3) => RankCircuits.Cash.L.orClash _ _ _ _ q344 q345
                                                                  (RankCircuits.Cash.L.negD _ _ _ q349 q336) :); have q352 := (@RankCircuits.Cash.L.unpackD ℝ q7 q338 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q351) :);
                                                                  have q385 := (@RankCircuits.Cash.L.weaken ℝ _ q63 1 3 rfl (RankCircuits.Cash.L.refute _ _ q172) :); have q387 := (fun (q374 : RankCircuits.Cash.L.D q378 3) =>
                                                                  RankCircuits.Cash.L.orClash _ _ _ _ q384 q385 q374 :); have q388 := (@RankCircuits.Cash.L.unpackD ℝ q7 q378 RankCircuits.Cash.Proof.Kind.eq
                                                                  (RankCircuits.Cash.L.refute _ _ q387) :); have q404 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q368 q373)
                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q388 q397) q403 :); have q429 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q404
                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q416 q419) q428 :); have q440 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q352 q360) q429 q439 :);
                                                                  have q454 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q335 q440 q453 :);
                                                                  have q478 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q265 q454 q477 :); have q511 := (fun
                                                                  (q497 : RankCircuits.Cash.L.D q500 3) => RankCircuits.Cash.L.orClash _ _ _ _ q506 (@RankCircuits.Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true)
                                                                  (RankCircuits.Cash.L.refute _ _ q153)) (RankCircuits.Cash.L.negD _ _ _ q509 q497) :); have q512 := (@RankCircuits.Cash.L.unpackD ℝ q7 q500 RankCircuits.Cash.Proof.Kind.eq
                                                                  (RankCircuits.Cash.L.refute _ _ q511) :); have q520 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q496
                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q512 q519) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q376 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q376)
                                                                  (@RankCircuits.Cash.Proof.right0 ℝ _ q517 q503 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q517) (@RankCircuits.Cash.Proof.aj ℝ _ _ q503))
                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q529 := (fun (q527 : RankCircuits.Cash.L.D q120 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _
                                                                  (RankCircuits.Cash.L.refute _ _ q138) q527 (RankCircuits.Cash.L.refute _ _ q136) rfl :); have q556 := (fun (q521 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node
                                                                  (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                  ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q523) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q524
                                                                  (@RankCircuits.Cash.L.ratio ℝ _ _ _ _ _ _ _ _ q267 q191 q315 (@RankCircuits.Cash.Proof.hpos ℝ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q18
                                                                  (@Eq.refl Bool true)) q192) q526 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q523 _ _ q523 q484 (@RankCircuits.Cash.Proof.azl ℝ _ q523)) _ _ _ _
                                                                  (RankCircuits.Cash.L.refute _ _ q529) q532 q554 q521 rfl :); have q559 := (RankCircuits.Cash.L.negD _ _ _ q558 (RankCircuits.Cash.L.refute _ _ q556) :);
                                                                  have q561 := (@RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                  (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q560) RankCircuits.Cash.Proof.Kind.ge q559 :);
                                                                  have q573 := (@RankCircuits.Cash.L.weaken ℝ _ q11 1 3 rfl (RankCircuits.Cash.L.refute _ _ q136) :); have q575 := (fun (q562 : RankCircuits.Cash.L.D q565 3) =>
                                                                  RankCircuits.Cash.L.orClash _ _ _ _ q572 q573 q562 :); have q576 := (@RankCircuits.Cash.L.unpackD ℝ q7 q565 RankCircuits.Cash.Proof.Kind.eq
                                                                  (RankCircuits.Cash.L.refute _ _ q575) :); have q589 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q561 (RankCircuits.Cash.Proof.heqMul _ _ _ q576 q583) q588 :);
                                                                  have q607 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q589 (RankCircuits.Cash.Proof.heqMul _ _ _ q598 q601) q606 :);
                                                                  have q618 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q520 q607 q617 :);
                                                                  have q646 := (@RankCircuits.Cash.L.weaken ℝ _ q55 1 3 rfl (RankCircuits.Cash.L.refute _ _ q180) :); have q651 := (fun (q637 : RankCircuits.Cash.L.D q639 3) =>
                                                                  RankCircuits.Cash.L.orClash _ _ _ _ q645 q646 (RankCircuits.Cash.L.negD _ _ _ q649 q637) :);
                                                                  have q652 := (@RankCircuits.Cash.L.unpackD ℝ q7 q639 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q651) :);
                                                                  have q659 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q633 q636) (RankCircuits.Cash.Proof.heqMul _ _ _ q652 q658)
                                                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ q622 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                  have q674 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q659 (RankCircuits.Cash.Proof.heqMul _ _ _ q670 q673)
                                                                  (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q305 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q305 _ _ q305 q661 (@RankCircuits.Cash.Proof.azl ℝ _ q305))
                                                                  (@RankCircuits.Cash.Proof.aj ℝ _ _ q305)) :); have q686 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q674
                                                                  (RankCircuits.Cash.Proof.heqMul _ _ _ q680 q685) (@RankCircuits.Cash.Proof.both ℝ _ _ q305 q683 q684 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q683 _ _
                                                                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ q683) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q305 q684) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                  have q700 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q618 q686 q699 :);
                                                                  have q715 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q478 q700 q714 :);
                                                                  have q718 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q189 q715 q717 :); (RankCircuits.Cash.Proof.hfalse q718 :)
                                                                exact Classical.byContradiction q719)
  (set_option backward.isDefEq.respectTransparency false in
   have q4 := fun (q1 : (¬stake (scene (t f)) - 1 / Nat.cast (Stage.A p) ^ 30 ≤ stake (head f) :)) => have q2 : ((stake (head f)) : ℝ) < (stake (scene (t f)) - 1 / Nat.cast (Stage.A p) ^ 30 :) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination this + q2 + ge : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q4)

end Step
end OAI.NumberTheory.EllipticRank.Geo
