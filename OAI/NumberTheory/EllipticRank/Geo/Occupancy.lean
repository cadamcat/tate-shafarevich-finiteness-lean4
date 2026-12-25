-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot
public import OAI.NumberTheory.EllipticRank.Geo.Freq

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open Finset Housing Apex
open scoped Classical

theorem fin_occ {n : ℕ} {l u : ℝ} (h : l ≤ u) :
    let x := n * freq (fun i : Fin n => l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u)
    x ≤ u-l+1 ∧ (-1 < l → u < n → u-l-1 ≤ x) := by
  dsimp only
  let s := Icc ⌈l⌉ ⌊u⌋
  have hs (i : ℤ) : i ∈ s ↔ l ≤ (i : ℝ) ∧ (i : ℝ) ≤ u :=
    mem_Icc.trans (and_congr Int.ceil_le Int.le_floor)
  have count : |(Fintype.card s : ℝ) - (u-l)| ≤ 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := ⌊u⌋ + 1
     let q3 := Nat.cast (Int.toNat (q2 - ⌈l⌉)) - (u - l)
     let q4 := |q3|
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := |q3|
     have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q10 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     have q11 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q8 q9 q10
     have q12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ u l _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ u) (@RankCircuits.Cash.Proof.normNeg ℝ _ l _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ l)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q11
     have q13 := @RankCircuits.Cash.Rules.castIntToNat ℝ q6 (q2 - ⌈l⌉)
     have q14 := Eq.trans q13 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
     let q15 : ℝ := Int.cast (q2 - ⌈l⌉)
     let q16 := max q15 0
     let q17 := RankCircuits.Cash.Proof.pre q16 1 RankCircuits.Cash.Proof.eps
     have q18 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps))
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)))
     have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 q12 q18
     have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q20
     let q22 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)
     have q23 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q22
     have q24 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
       (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17))
     have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q21 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q23 q24)
     have q27 := fun (q5 : q7 = q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q25 q5
     have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q29 q30 q10
     have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q32 q10
     have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q33) q21 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q22 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q22) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q36 := fun (q28 : q7 = -q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q34 q28
     have q37 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q3)
     have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ l _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ l _ _
       (@RankCircuits.Cash.Proof.normAtom ℝ _ l) q30) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (And.left (RankCircuits.Cash.Rules.realCeil l))
     have q40 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Int.cast ⌊u⌋)
     have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (Int.cast ⌊u⌋) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
       (Int.cast ⌊u⌋) 1 RankCircuits.Cash.Proof.eps))
     have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 u) (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q41) q42
     have q44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 (And.left (RankCircuits.Cash.Rules.realFloor u))
     have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q46
     have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q47 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q51 := Eq.trans (@RankCircuits.Cash.Rules.castIntAdd ℝ q6 ⌊u⌋ 1) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q40 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntNum ℝ _ 1) (@RankCircuits.Cash.Proof.normNat ℝ _ 1))
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
     have q52 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Int.cast ⌈l⌉)
     have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps))
     have q55 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
       (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast ⌊u⌋) 1 RankCircuits.Cash.Proof.eps))
     have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q51 (RankCircuits.Cash.Proof.normNeg _ _ _ q52 q53) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q54 q55)
     have q57 := Eq.trans (@RankCircuits.Cash.Rules.castIntSub ℝ q6 q2 ⌈l⌉) q56
     have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.normNeg ℝ _ q16 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q16) q32) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q60 := fun (q50 : q16 = q15) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q58 q50
     have q63 := fun (q61 : q16 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q16 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
       (@RankCircuits.Cash.Proof.normNeg ℝ _ q16 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q16) q32) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q61
     have q64 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q6 q15 0)
     let q66 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     have q67 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
     have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ u l _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 u) (@RankCircuits.Cash.Proof.normNeg ℝ _ l _ _
       (@RankCircuits.Cash.Proof.normAtom ℝ _ l) q30) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) h
     have q70 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q71 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q29 q70) q30 q70
     have q72 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17))
     have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q80 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
       (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps))
     have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (Int.cast ⌊u⌋) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q82 q10
     have q84 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q81 q83 q10
     have q85 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
       (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)))
     have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q84 q85
     have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ u _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.normOne ℝ q6)
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.normNeg ℝ _ u _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 u) q8) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (And.right (RankCircuits.Cash.Rules.realFloor u))
     have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q93 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q46 q92 q10
     have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q93 q41 q10
     have q95 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q16) (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q94) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q96 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q6 q15 0)
     have q97 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 q96
     have q98 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q99 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
       (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps))
     have q100 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
       (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps))
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)))
     have q101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q99 q100
     have q102 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast ⌊u⌋) 1 RankCircuits.Cash.Proof.eps))
     have q103 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q75 q102
     have q104 := @RankCircuits.Cash.Proof.aj ℝ q6 q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast ⌊u⌋) 1 RankCircuits.Cash.Proof.eps))
     have q105 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q103 q104
     have q106 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
       (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast ⌈l⌉) 1 RankCircuits.Cash.Proof.eps))
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.node q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
       (Int.cast ⌊u⌋) 1 RankCircuits.Cash.Proof.eps)))
     have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q105 q106
     have q109 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ l _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ l)
       (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (RankCircuits.Cash.Proof.normNeg _ _ _ q52 q53) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (And.right
       (RankCircuits.Cash.Rules.realCeil l))
     have q115 := fun (q1 : ¬q4 ≤ 1) => have q49 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q89 := (fun
       (q38 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps))
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)))) =>
       have q45 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q38 q44 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.left1 ℝ _ q22 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q22 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q68 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q67 q38
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q73 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q68 q69 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q71 q72) :); have q74 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q73 q49
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.left0 ℝ _ q22 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
       have q77 := (fun (q65 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q66) => have q76 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 q74 q75 :);
       (RankCircuits.Cash.Proof.hfalse q76 :) :); have q78 := (Or.resolve_right (Or.imp q60 q63 (And.right q64)) q77 :); have q79 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q49 q78 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q87 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q79 q86 :); have q88 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q87
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q53 q9 q10) :); (RankCircuits.Cash.Proof.hfalse q88 :) :); have q110 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q49 q109 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q113 := (fun
       (q90 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps))
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q22 q66))) => have q108 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q90 q97 q107 :);
       have q111 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q108 q110 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q53 q9 q10) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q22 _ _ _ _ q81 q102) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q112 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 q111 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q46 q29 q10) q41 q10) :);
       (RankCircuits.Cash.Proof.hfalse q112 :) :); (Or.elim (Or.imp q27 q36 (And.right (And.right q37))) q89 q113 :)
     exact Classical.byContradiction q115)
  let P := fun i : Fin n => l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u
  have hc := card_mul_freq P
  rw [Fintype.card_fin] at hc
  rw [hc]
  let f (i : {i // P i}) : s :=
    ⟨i.val.val,(hs _).mpr (by rw [Int.cast_natCast]; exact i.property)⟩
  constructor
  · have := Fintype.card_le_of_injective f (by
      intro i j eq
      apply Subtype.ext; apply Fin.ext
      exact Int.ofNat_inj.mp (congrArg Subtype.val eq : (f i).val = (f j).val))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast (Fintype.card { a // P a })
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q4 := Fintype.card ↥s
     let q5 := Nat.cast q4 - (u - l)
     let q6 := |q5|
     let q7 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) q8
     have q10 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
     have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q9 q10
     have q12 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 count
     have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 l) q13
     let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps)
     let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)
     have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 u) q14 (@RankCircuits.Cash.Proof.ajs ℝ q3 q15 q16)
     have q18 := @RankCircuits.Cash.Proof.ajs ℝ q3 q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q19 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q16) q15
     have q20 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q18 q19)
     have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q23 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q24 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q21 q22 q23
     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q25 q23
     have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q26) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q29 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card { i // P i }) q4 this
     have q30 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast q4)
     have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q31
     let q33 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q4) 1 RankCircuits.Cash.Proof.eps
     let q34 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
     have q35 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33) q34
     have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q30 q32 q35
     have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q30 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q17 (@RankCircuits.Cash.Proof.both ℝ _ q16 q15 _ _ _ _ _ q22 q25 q23)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33) q15 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q33) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q38 q39 q23
     have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q40 q23
     have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q37 q41) (@RankCircuits.Cash.Proof.right1 ℝ _ q16 _ _ _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ q15 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q15 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q16 _))
     have q43 := @And.right (0 ≤ |q5|) (q5 ≤ |q5| ∧ -q5 ≤ |q5| ∧ (|q5| = q5 ∨ |q5| = -q5)) (@RankCircuits.Cash.Rules.abs_rule ℝ q3 q5)
     have q44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q42 (And.left q43)
     let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     have q46 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.azr ℝ q3 q45)
     have q47 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.aj ℝ q3 q15 q45)
     have q48 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q34 q16) (RankCircuits.Cash.Proof.node q15 q45)
     have q49 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q34 q16) q47 q48
     have q50 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q36 q29) q44 q49
     have q51 := @RankCircuits.Cash.Proof.right0 ℝ _ q15 q45 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q45 q38 (@RankCircuits.Cash.Proof.azl ℝ q3 q45)
     have q52 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q45
     have q53 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q34 _ _ q31 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q13 q53
     have q55 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 q51 q52
     have q58 := fun (q1 : ¬q2 ≤ u - l + 1) => have q28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q56 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 q50 q55 :); have q57 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 q56
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q45 _ _ _ q21 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) q23) :); (RankCircuits.Cash.Proof.hfalse q57 :)
     exact Classical.byContradiction q58)
  · intro hl hu
    have hf : Function.Surjective f := by
      rintro ⟨z,hz⟩
      obtain ⟨a,b⟩ := (hs _).mp hz
      have zl : -1 < z := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              have q3 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q3
                              have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q6 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                              have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 l) (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q5) q6
                              have q8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 hl
                              have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Int.cast z)
                              have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 l) q10
                              have q12 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast z) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps))
                              have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 q11 q12
                              have q14 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q13 a
                              have q15 := Eq.trans (@RankCircuits.Cash.Rules.castIntNum ℝ q2 1) (@RankCircuits.Cash.Proof.normNat ℝ q2 1)
                              have q16 := Eq.trans (@RankCircuits.Cash.Rules.castIntNeg ℝ q2 1) (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q3)
                              have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Int.cast z) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q18 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                (Int.cast z) 1 RankCircuits.Cash.Proof.eps))
                              have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q17) q18
                              have q22 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                              have q23 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q3 q10 q22
                              have q25 := fun (q1 : ¬-1 < z) => have q20 := (@RankCircuits.Cash.Proof.sendCmp ℝ q2 ℤ (RankCircuits.Cash.embeddingInt ℝ) RankCircuits.Cash.Proof.Kind.ge z (-1) (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                have q21 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q14 (RankCircuits.Cash.Proof.certify _ _ _ _ q19 q20) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q17
                                (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q24 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 q21 q23 :); (RankCircuits.Cash.Proof.hfalse q24 :)
                              exact Classical.byContradiction q25)
      have zu : z < (n : ℤ) := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Int.cast z)
                                   have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast n)
                                   have q5 := Eq.trans (@RankCircuits.Cash.Rules.castIntNat ℝ q2 n) q4
                                   have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Int.cast z) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                     (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps))
                                   have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q6) q7
                                   have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 u) q10
                                   have q12 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                     (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps))
                                   have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q11 q12
                                   have q14 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q13 hu
                                   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Int.cast z) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q16 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                     (RankCircuits.Cash.Proof.pre (Int.cast z) 1 RankCircuits.Cash.Proof.eps))
                                   have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 u) (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q15) q16
                                   have q18 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q17 b
                                   have q19 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q14 q18 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q21 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                   have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q20 q21
                                   have q24 := fun (q1 : ¬z < Nat.cast n) => have q9 := (@RankCircuits.Cash.Proof.sendCmp ℝ q2 ℤ (RankCircuits.Cash.embeddingInt ℝ) RankCircuits.Cash.Proof.Kind.ge (Nat.cast n) z
                                     (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q23 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q8 q9) q19 q22 :);
                                     (RankCircuits.Cash.Proof.hfalse q23 :)
                                   exact Classical.byContradiction q24)
      have : z.toNat < n := by omega
      have e : (z.toNat : ℤ) = z := by omega
      refine ⟨⟨⟨z.toNat,this⟩, ?_⟩, Subtype.ext e⟩
      change _ ≤ (z.toNat : ℝ) ∧ (z.toNat : ℝ) ≤ _
      rw [← Int.cast_natCast, e]
      exact ⟨a,b⟩
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast (Fintype.card { a // P a })
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q4 := Fintype.card ↥s
     let q5 := Nat.cast q4 - (u - l)
     let q6 := |q5|
     let q7 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) q8
     have q10 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
     have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q9 q10
     have q12 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 count
     have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q13
     have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 l) q15
     let q17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps)
     let q18 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)
     have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 u) q16 (@RankCircuits.Cash.Proof.ajs ℝ q3 q17 q18)
     have q20 := @RankCircuits.Cash.Proof.ajs ℝ q3 q18 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q21 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q18
     have q22 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.aj ℝ q3 q21 q17)
     have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q14 q22
     let q24 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q25
     have q27 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q21 q17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
     have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q23 q26 q27
     have q30 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast q4)
     have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q32 q33
     let q35 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q4) 1 RankCircuits.Cash.Proof.eps
     let q36 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre l 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
       (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps))
     have q37 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q36
     have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q30 (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q34) q37
     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre u 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q40 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q39 q33
     have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := @RankCircuits.Cash.Proof.both ℝ _ q36 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (RankCircuits.Cash.Proof.node q18 q17) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q35) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q40 q41 q33
     have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q44 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q18 q17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q36 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q35) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q34 q43 q33
     have q45 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q42) q44
     have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) q45 (@RankCircuits.Cash.Proof.right1 ℝ _ q36 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q36 _))
     have q47 := @And.right (0 ≤ |q5|) (q5 ≤ |q5| ∧ -q5 ≤ |q5| ∧ (|q5| = q5 ∨ |q5| = -q5)) (@RankCircuits.Cash.Rules.abs_rule ℝ q3 q5)
     have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 (And.left (And.right q47))
     let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     have q50 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.azr ℝ q3 q49)
     let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q52 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.aj ℝ q3 q51 q49)
     have q53 := @RankCircuits.Cash.Proof.aj ℝ q3 q36 (RankCircuits.Cash.Proof.node q51 q49)
     have q54 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q4 (Fintype.card { i // P i }) (Fintype.card_le_of_surjective _ hf)
     have q55 := RankCircuits.Cash.Proof.certify _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ q51 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q30 q41)
       (@RankCircuits.Cash.Proof.aj ℝ _ q51 _)) q54
     have q56 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q48 q55 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q52 q53)
     have q57 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q58 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 q57) q32 q57
     have q59 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q49
     have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q61 := @RankCircuits.Cash.Proof.right0 ℝ _ q51 q49 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24) RankCircuits.Cash.Proof.z q49 q60 (@RankCircuits.Cash.Proof.azl ℝ q3 q49)
     have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q61 q59
     have q65 := fun (q1 : ¬u - l - 1 ≤ q2) => have q29 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q63 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q29 q56 q62 :); have q64 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 q63
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q49 _ _ _ q13 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) q33) :); (RankCircuits.Cash.Proof.hfalse q64 :)
     exact Classical.byContradiction q65)

variable {n d : ℕ} {w s e : ℝ}

set_option maxHeartbeats 4000000 in
theorem knot_occ (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (x : ℝ) :
    let f := freq (fun i : Fin n => |knot w i - x| ≤ s/2)
    f ≤ s/w + 1/n ∧ (|x| + s/2 ≤ w/2 → s/w - 1/n ≤ f) := by
  let l := (x - s/2 + w/2) * (n/w) - 1/2
  let u := (x + s/2 + w/2) * (n/w) - 1/2
  have m : l ≤ u := by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q3 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                        have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3
                        have q5 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps))
                        have q6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 s) q4 q5
                        have q7 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q6 hs
                        have q8 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast n)
                        have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3
                        have q10 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps))
                        have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q8 q9 q10
                        have q12 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 n)
                        have q14 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps))
                        have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (w⁻¹)) q9 q14
                        have q17 := fun (q13 : 0 < w⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 q13
                        let q19 := RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps
                        have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w) q20
                        have q22 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
                        have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q21 q22
                        have q25 := fun (q18 : w ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 q18
                        have q26 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 w)
                        have q28 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                        have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w) q4 q28
                        have q30 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 hw
                        have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q33 := fun (q27 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19)) => have q32 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q27 q30 q31 :);
                          (RankCircuits.Cash.Proof.hfalse q32 :)
                        have q34 := Or.resolve_right (Or.imp q17 q25 (And.left (And.right q26))) q33
                        have q35 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)
                        have q36 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 q35
                        have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                        have q38 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q12 q34 q37
                        let q39 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)
                        have q40 := RankCircuits.Cash.Proof.preL s _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q39)
                        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                        have q42 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q7 q38 q41
                        have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q44 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                        have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q44 rfl
                        have q46 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q45
                        have q47 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps)
                        have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q47 rfl
                        have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 s) q46 q48
                        have q50 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 s 2) q49
                        have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                        have q52 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩
                          (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps))
                        have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) (RankCircuits.Cash.Proof.normNeg _ _ _ q50 q51) q52
                        have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q19) rfl
                        have q55 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w) q46 q54
                        have q56 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 w 2) q55
                        have q57 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q53 q56 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        have q58 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q39)
                        have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q58 rfl
                        have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q40 rfl
                        let q61 := RankCircuits.Cash.Proof.pre w 1 q39
                        let q62 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q61
                        let q63 := RankCircuits.Cash.Proof.pre s 1 q39
                        let q64 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q63
                        have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 (@RankCircuits.Cash.Proof.ajs ℝ q2 q62 q64)
                        have q66 := RankCircuits.Cash.Proof.preL x _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q39)
                        have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                        let q68 := RankCircuits.Cash.Proof.pre x 1 q39
                        let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                        have q70 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q64 q62) q69
                        have q71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q67 q70
                        have q72 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q57 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ _ w) (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normAtom ℝ q2
                          (w⁻¹)) q37)) q71
                        have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q44 rfl
                        have q74 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q46 q73
                        have q75 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 2) q74
                        have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                        have q77 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q72 (RankCircuits.Cash.Proof.normNeg _ _ _ q75 q76) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q69 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q64 q62 _ _ _
                          (@RankCircuits.Cash.Proof.ajs ℝ _ q64 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q62)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q69))
                        have q78 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ x _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 x) q50 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q56
                          (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        have q79 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (Nat.cast n) w
                        have q80 := Eq.trans q79 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (w⁻¹)) q37)
                        have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q40 rfl
                        let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q63
                        have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q81 (@RankCircuits.Cash.Proof.ajs ℝ q2 q62 q82)
                        have q84 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q82 q62) q69
                        have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q67 q84
                        have q86 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q78 q80 q85
                        have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q86 (RankCircuits.Cash.Proof.normNeg _ _ _ q75 q76) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q69 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q82 q62 _ _ _
                          (@RankCircuits.Cash.Proof.ajs ℝ _ q82 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q62)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q69))
                        have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                        have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q63 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                        have q91 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q82 (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q64 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q89 q90 q3
                        have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q61 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                        have q93 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q82) q62 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q64) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q61) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q91 q92 q3
                        have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q93 q88 q3
                        have q95 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q63 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                        let q96 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63
                        have q97 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q89 q95 (@RankCircuits.Cash.Proof.azl ℝ q2 q96)
                        have q98 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q97 q92 (@RankCircuits.Cash.Proof.azr ℝ q2 q96)
                        have q99 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q88 (@RankCircuits.Cash.Proof.azr ℝ q2 q96)
                        have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q77 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q94) q99
                        have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q104 := fun (q1 : ¬l ≤ u) => have q101 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q100 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                          have q103 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q42 q101 q102 :); (RankCircuits.Cash.Proof.hfalse q103 :)
                        exact Classical.byContradiction q104)
  have len : u - l = s/w*n := by dsimp [l,u]; ring
  have a (i : Fin n) :
      |knot w i - x| ≤ s/2 ↔ l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u := by
    have p : 0 < (n : ℝ) := by positivity
    unfold knot l u
    rw [abs_le]
    field_simp
    constructor <;> rintro ⟨al,au⟩ <;> constructor <;> linarith only [al,au]
  rw [freq_congr a]
  obtain ⟨b,c⟩ := fin_occ (n := n) m
  rw [len] at b c
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := freq fun (a : Fin n) => l ≤ Nat.cast a.val ∧ Nat.cast a.val ≤ u
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
     have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast n)
     have q6 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q7 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q3) (@RankCircuits.Cash.Proof.normOne ℝ q3) q6
     have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ q7 q8
     let q10 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
     have q11 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q9 q11
     have q13 := @RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 n rfl hn
     have q14 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
     have q15 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q4 (RankCircuits.Cash.Proof.certify _ _ _ _ q12 q13) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q8 q14)
     have q16 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)
     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s _ _ _ 1 q16) rfl
     have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (w⁻¹)) q17
     have q19 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 s w) q18
     have q20 := @RankCircuits.Cash.Rules.div_rule ℝ q3 1 (Nat.cast n)
     have q21 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((Nat.cast n)⁻¹)
     let q22 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q22) rfl
     have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q21 q23
     have q25 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q19 (Eq.trans q20 q24) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q29 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q27 q28
     let q30 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) RankCircuits.Cash.Proof.eps
     have q31 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q30) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre s 1
       (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22))
     have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q29) q31
     have q34 := RankCircuits.Cash.Proof.preR (w⁻¹) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q10)
     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR s _ _ _ 1 q34) rfl
     have q36 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q22)
     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
     let q38 := RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 q10)
     let q39 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     let q40 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q22
     let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40
     have q42 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q35 q37 (@RankCircuits.Cash.Proof.aj ℝ q3 q39 q41)
     have q43 := @RankCircuits.Cash.Proof.preL ℝ _ (Nat.cast n) RankCircuits.Cash.Proof.eps q30 q30 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q30)
     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
     let q45 := RankCircuits.Cash.Proof.pre (Nat.cast n) (nat_lit 1) q30
     have q46 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q45) (RankCircuits.Cash.Proof.node q39 q41)
     have q47 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q44 q42 q46
     have q49 := RankCircuits.Cash.Proof.preL (w⁻¹) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q10)
     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s _ _ _ 1 q49) rfl
     have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q19 q5 q50
     have q52 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q44
     have q55 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38))
       (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q45)
     have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q52 (RankCircuits.Cash.Proof.normNeg _ _ _ q54 q53) q55
     have q57 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 b
     have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
     have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q59) q60
     have q63 := fun (q58 : @Eq ℝ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q61 q58
     have q65 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q41
     have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
     have q68 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast n) ((Nat.cast n)⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40) q5 q21 q67
     have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q68 q66) q65
     have q71 := fun (q64 : HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)⁻¹ = OfNat.ofNat (nat_lit 1)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q69 q64
     have q72 := @RankCircuits.Cash.Rules.inv_rule ℝ q3 (Nat.cast n)
     have q73 := And.right (And.right (And.right (And.right q72)))
     have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q77 := fun (q74 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10)) => have q76 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q74 q15 q75 :);
       (RankCircuits.Cash.Proof.hfalse q76 :)
     have q78 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
     have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q78 rfl
     have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q40) (@Eq.refl Bool true)
     have q81 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40)
     have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q80 q81
     have q83 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q63 q71 q73) q77) q82
     have q84 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q57 q83 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q86 := fun (q1 : ¬q2 ≤ s / w + OfNat.ofNat (nat_lit 1) / Nat.cast n) => have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 (@RankCircuits.Cash.Proof.negLE ℝ _ q2 _ q1) :);
       have q48 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q15 q33 q47 :); have q85 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 q84
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q39 q41 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q40 _ _
       (@Eq.refl Bool true)) q28) q53 q28) :); (RankCircuits.Cash.Proof.hfalse q85 :)
     exact Classical.byContradiction q86)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := freq fun (a : Fin n) => l ≤ Nat.cast a.val ∧ Nat.cast a.val ≤ u
     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q6 := RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q7 := RankCircuits.Cash.Proof.preL s _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
     have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (w⁻¹)) q8
     have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 s w) q9
     have q11 := @RankCircuits.Cash.Rules.div_rule ℝ q5 1 (Nat.cast n)
     have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q5 ((Nat.cast n)⁻¹)
     let q13 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q13) rfl
     have q15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q12 q14
     have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q11 q15) q16
     have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q17 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     let q19 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) RankCircuits.Cash.Proof.eps
     have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q20
     let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre s 1 q6)
     let q23 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q19
     have q24 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (RankCircuits.Cash.Proof.node q22 q23)
     have q25 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q22 q23) q24
     have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 q21 q25
     have q28 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
     have q29 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast n)
     have q30 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q31 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q5) (@RankCircuits.Cash.Proof.normOne ℝ q5) q30
     have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ q31 q32
     let q34 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
     let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
     have q36 := @RankCircuits.Cash.Proof.ajs ℝ q5 q35 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q29 q33 q36
     have q38 := @RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 n rfl hn
     have q39 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.azl ℝ q5 q35)
     have q40 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q28 (RankCircuits.Cash.Proof.certify _ _ _ _ q37 q38) q39
     have q41 := RankCircuits.Cash.Proof.preL (w⁻¹) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q34)
     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s _ _ _ 1 q41) rfl
     have q43 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q34)
     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 (@Eq.refl Bool true)
     let q45 := RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 q34)
     let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45
     let q47 := RankCircuits.Cash.Proof.pre q4 1 q34
     let q48 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q47
     have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@RankCircuits.Cash.Proof.aj ℝ q5 q46 q48)
     have q50 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q13)
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 rfl
     let q52 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q13
     have q53 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52) (RankCircuits.Cash.Proof.node q46 q48)
     have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q49 q53
     have q56 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q34)
     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
     let q58 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q47
     have q59 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast n) q4 q35 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q58 q29 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q57
     have q60 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q10 q29 q42
     have q61 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q32
     have q62 := @RankCircuits.Cash.Proof.ajs ℝ q5 q46 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q60 q61 q62
     have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
     let q67 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45
     have q68 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q46 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q67 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q64 q65 q66
     have q69 := @RankCircuits.Cash.Proof.ajs ℝ q5 q58 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q67)
     have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q59 (RankCircuits.Cash.Proof.normNeg _ _ _ q63 q68) q69
     have q72 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q72 rfl
     have q74 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q73
     let q75 := RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps
     have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q75) rfl
     have q77 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) q74 q76
     have q78 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 w 2) q77
     have q79 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps)
     have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q79 rfl
     have q81 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s) q74 q80
     have q82 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 s 2) q81
     let q83 := RankCircuits.Cash.Proof.pre |x| 1 RankCircuits.Cash.Proof.eps
     have q84 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps))
     have q85 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|x|)) q82 q84
     have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q86 q87 q66
     have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q78 (RankCircuits.Cash.Proof.normNeg _ _ _ q85 q88) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q91 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q75) rfl
     have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q83) rfl
     have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q79 rfl
     let q95 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre s 1 RankCircuits.Cash.Proof.eps)
     have q96 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q83) q95
     have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q96
     let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75
     have q99 := @RankCircuits.Cash.Proof.aj ℝ q5 q98 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q83) q95)
     have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q97 q99
     let q102 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
     have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q104 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x) q103
     have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q106 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102)
     have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|x|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q104 q105) q106
     have q108 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 x)
     have q109 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q107 (And.left (And.right q108))
     have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q83) rfl
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) rfl
     have q112 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q83) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q102)
     have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q111 q112
     have q114 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q109 q91 q113
     have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q83 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q116 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.azl ℝ q5 q95)
     have q117 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q116 (@RankCircuits.Cash.Proof.aj ℝ q5 q98 q95)
     have q118 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q98 q95) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q102)
     have q119 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q117 q118
     have q122 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q66
     have q123 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
     have q124 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (w⁻¹)) q122 q123
     have q126 := fun (q121 : 0 < w⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 q121
     have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q129 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) q128
     let q130 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75
     have q131 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q129 (@RankCircuits.Cash.Proof.azl ℝ q5 q130)
     have q133 := fun (q127 : w ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q131 q127
     have q134 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 w)
     have q136 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q66
     have q137 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) q136 (@RankCircuits.Cash.Proof.azr ℝ q5 q98)
     have q138 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q137 hw
     have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q141 := fun (q135 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q130) => have q140 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q135 q138 q139 :); (RankCircuits.Cash.Proof.hfalse q140 :)
     have q142 := Or.resolve_right (Or.imp q126 q133 (And.left (And.right q134))) q141
     have q143 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
     have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
     have q145 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q40 q142 q144
     let q146 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q6
     have q147 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q146)
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
     have q149 := RankCircuits.Cash.Proof.preL s _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q146)
     have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q149 rfl
     let q151 := RankCircuits.Cash.Proof.pre w 1 q146
     let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q151
     let q153 := RankCircuits.Cash.Proof.pre s 1 q146
     let q154 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q153
     have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q148 q150 (@RankCircuits.Cash.Proof.ajs ℝ q5 q152 q154)
     have q156 := RankCircuits.Cash.Proof.preL x _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q146)
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q156 rfl
     let q158 := RankCircuits.Cash.Proof.pre x 1 q146
     have q159 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q154 q152) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q158)
     have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q157 q159
     have q162 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q82 q87)
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q78 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q163 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (Nat.cast n) w
     have q164 := Eq.trans q163 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q35 _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (w⁻¹)) q144)
     have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q147 rfl
     have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q149 rfl
     let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q151
     let q169 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q153
     have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q167 (@RankCircuits.Cash.Proof.ajs ℝ q5 q168 q169)
     have q171 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q169 q168) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q158)
     have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q165 q171
     have q173 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q162 q164 q172
     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q72 rfl
     have q175 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q74 q174
     have q176 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 2) q175
     have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q178 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q173 (RankCircuits.Cash.Proof.normNeg _ _ _ q176 q177) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q169 q168 _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q169 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q168)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q151 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q153 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q153
     have q184 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q169 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q183 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q181 q182 q66
     have q185 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q184 q180 q66
     have q186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q185 q179 q66
     have q187 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q188 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q183
     let q189 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q183
     have q190 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q183 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q189 q187 q188
     let q191 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q151
     have q192 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q190 (@RankCircuits.Cash.Proof.aj ℝ q5 q189 q191)
     have q193 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q189 q191) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q158)
     have q194 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q192 q193
     have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q61 (RankCircuits.Cash.Proof.normNeg _ _ _ q178 q186) q194
     have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q151) (@Eq.refl Bool true)
     have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
     have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q153) (@Eq.refl Bool true)
     let q200 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
     have q201 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q200
     have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q198 q199 q201
     let q203 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q200
     let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q151
     have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q202 q197 (@RankCircuits.Cash.Proof.aj ℝ q5 q203 q204)
     have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q158) (@Eq.refl Bool true)
     let q207 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q158
     have q208 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q203 q204) q207
     have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q206 q208
     have q211 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q200 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q200 q32
       (@RankCircuits.Cash.Proof.azl ℝ q5 q200)
     have q212 := @RankCircuits.Cash.Proof.right0 ℝ _ q203 q204 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q200 (RankCircuits.Cash.Proof.node q200 q204) q211 (@RankCircuits.Cash.Proof.aj ℝ q5 q200 q204)
     have q213 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q200 q204) q207
     have q214 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q212 q213
     have q221 := fun (q219 : w = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q131 q219
     let q223 := RankCircuits.Cash.Proof.pre w 1 q6
     have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q223 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q225 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q225 rfl
     have q227 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 w) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (w⁻¹)) q226
     have q228 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q227 q224) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q230 := fun (q222 : w * w⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q228 q222
     have q231 := Or.imp q221 q230 (And.right (And.right (And.right q134)))
     have q234 := fun (q232 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q130) => have q233 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q232 q138 q139 :); (RankCircuits.Cash.Proof.hfalse q233 :)
     have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q34) rfl
     have q236 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q223)
     have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q236 rfl
     let q238 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q223
     have q239 := @RankCircuits.Cash.Proof.ajs ℝ q5 q35 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q238)
     have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q237 q239
     have q241 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q231 q234) q240
     have q242 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
     have q243 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q242 q174
     have q244 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|x|)) q82
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q87 q86 q66)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q247 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 q7
     have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q247 rfl
     have q249 := RankCircuits.Cash.Proof.preR (w⁻¹) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q83)
     have q250 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 q249
     have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q250 rfl
     let q252 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre s 1 q6)
     let q253 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q252
     let q254 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 q83)
     let q255 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q254
     have q256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q248 q251 (@RankCircuits.Cash.Proof.ajs ℝ q5 q253 q255)
     have q257 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 q225
     have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 rfl
     let q259 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q238
     have q260 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q255 q253) q259
     have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q256 q258 q260
     have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q238) (@Eq.refl Bool true)
     have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q254) (@Eq.refl Bool true)
     have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q252) (@Eq.refl Bool true)
     let q266 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q254
     let q267 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q252
     have q268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q264 q265 (@RankCircuits.Cash.Proof.aj ℝ q5 q266 q267)
     let q269 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q238
     have q270 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q266 q267) q269
     have q271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q263 q270
     have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q247 rfl
     have q275 := RankCircuits.Cash.Proof.preL x _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
     have q276 := RankCircuits.Cash.Proof.preR (Nat.cast n) _ _ _ 1 q275
     have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q276 rfl
     let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q252
     let q279 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre x 1 q6)
     let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q279
     have q281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q277 (@RankCircuits.Cash.Proof.ajs ℝ q5 q278 q280)
     have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q257 rfl
     have q283 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q280 q278) q269
     have q284 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q281 q282 q283
     have q285 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ x _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x) q82
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q78 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q164 q284
     have q286 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q285 (RankCircuits.Cash.Proof.normNeg _ _ _ q176 q177) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q269 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q280 q278 _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q280 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q278)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q269))
     have q287 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q288 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q286 (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q287) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q269 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q269 _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q252 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q291 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q266 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q266 q177
       (@RankCircuits.Cash.Proof.azl ℝ q5 q266)
     let q292 := RankCircuits.Cash.Proof.node q266 q280
     have q293 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q280 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q266) q266 q292 q291 (@RankCircuits.Cash.Proof.aj ℝ q5 q266 q280)
     have q294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q293 q290 (@RankCircuits.Cash.Proof.azr ℝ q5 q292)
     have q295 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q238 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     let q296 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34
     have q297 := @RankCircuits.Cash.Proof.right0 ℝ _ q269 q296 q269 q259 (RankCircuits.Cash.Proof.node q259 q296) q295 (@RankCircuits.Cash.Proof.aj ℝ q5 q259 q296)
     have q298 := @RankCircuits.Cash.Proof.aj ℝ q5 q292 (RankCircuits.Cash.Proof.node q259 q296)
     have q299 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q294 q297 q298
     have q301 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ x _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|x|)) q104 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       (And.left q108)
     have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q250 rfl
     have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q276 rfl
     have q304 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q254) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q279)
     have q305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q303 q304
     have q306 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q301 q145 q305
     have q313 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q287) (@RankCircuits.Cash.Proof.azl ℝ q5 q296)
     have q315 := fun (q312 : @Eq ℝ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q313 q312
     have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q318 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q13)
     have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q318 rfl
     let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     have q321 := @RankCircuits.Cash.Proof.normMul ℝ _ (Nat.cast n) ((Nat.cast n)⁻¹) q35 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q320 q29 q12 q319
     have q322 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q321 q317) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q324 := fun (q316 : HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)⁻¹ = OfNat.ofNat (nat_lit 1)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q322 q316
     have q325 := @RankCircuits.Cash.Rules.inv_rule ℝ q5 (Nat.cast n)
     have q326 := And.right (And.right (And.right (And.right q325)))
     have q328 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q330 := fun (q327 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q296) => have q329 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q327 q40 q328 :);
       (RankCircuits.Cash.Proof.hfalse q329 :)
     have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 rfl
     have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q52) (@Eq.refl Bool true)
     have q333 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q320
     have q334 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q320 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q320) q331 q332 q333
     have q335 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q315 q324 q326) q330) q334
     have q336 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q67 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q67 q32
       (@RankCircuits.Cash.Proof.azl ℝ q5 q67)
     have q337 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q67) q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q67
       (RankCircuits.Cash.Proof.node q67 q58) q336 (@RankCircuits.Cash.Proof.aj ℝ q5 q67 q58)
     have q338 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q67 q58) q320
     have q339 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q337 q338
     exact fun (q1 : |x| + s / 2 ≤ w / 2) => have q90 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q1 :); have q101 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q90 q91 q100 :);
       have q120 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q101 q114 q119 :);
       have q161 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q120 q145 q160 :); have q217 := (fun (q71 : ¬-1 < l) =>
       have q196 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q195 (RankCircuits.Cash.Proof.negLT _ _ _ q71) :); have q210 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q196 q91 q209 :);
       have q215 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 q210 q214 :); have q216 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q161 q215
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q207 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q154 q152 q200 q204 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q153 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q151 _ _
       (@Eq.refl Bool true)) q66) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q158 _ _ (@Eq.refl Bool true)) q66) :); (RankCircuits.Cash.Proof.hfalse q216 :) :);
       have q245 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q244 q1 :); have q246 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q245 q91 (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ _ q98 _
       (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ q95 _ _ q94 q93 (@RankCircuits.Cash.Proof.aj ℝ _ q95 _)) q92 (@RankCircuits.Cash.Proof.aj ℝ _ _ q98)) :);
       have q262 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q246 q145 q261 :); have q272 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q262 q242 q271 :);
       have q273 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q243 q272 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q269 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q266 q267 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q266) (@RankCircuits.Cash.Proof.aj ℝ _ _ q267)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q269)) :); have q309 := (fun (q218 : ¬u < Nat.cast n) =>
       have q289 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q288 (RankCircuits.Cash.Proof.negLT _ _ _ q218) :);
       have q300 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q273 q289 q299 :); have q307 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q300 q306
       (@RankCircuits.Cash.Proof.left0 ℝ _ q292 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q266 q280 _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q254 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q279 _ _
       (@Eq.refl Bool true)) q66) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q308 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q241 q307 (@RankCircuits.Cash.Proof.both ℝ _ _ q35 q259 q296 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q238 _ _ (@Eq.refl Bool true)) q287 q66) :); (RankCircuits.Cash.Proof.hfalse q308 :) :); have q310 := (c (Classical.byContradiction q217) (Classical.byContradiction q309) :);
       have q311 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q70 q310 :); have q340 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q311 q335 q339 :); have q342 := (fun (q3 : ¬s / w - OfNat.ofNat
       (nat_lit 1) / Nat.cast n ≤ q4) => have q27 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q4 q3) :);
       have q55 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 q40 q54 :); have q341 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q55 q340
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q320 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q46 q48 q67 q58 _ _ _ q65 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) q66) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q52 _ _
       (@Eq.refl Bool true)) q66) :); (RankCircuits.Cash.Proof.hfalse q341 :) :); (Classical.byContradiction q342 :))

abbrev Pad (d n : ℕ) := Fin d → Fin n

theorem card_pad : Fintype.card (Pad d n) = n^d := by simp [Pad]

theorem knotOccUp (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (he : 1/(n:ℝ) ≤ e * (s/w))
    (x : Fin d → ℝ) :
    Up (d*e) (freq (fun i : Pad d n => ∀ j, |knot w (i j) - x j| ≤ s/2)) ((s/w)^d) := by
  let Q := fun j (i : Fin n) => |knot w i - x j| ≤ s/2
  refine ((Up.of_linear (by positivity : 0 ≤ s/w + 1/n) (by positivity : 0 ≤ s/w)
    (by linarith only [he] : _ ≤ (1+e)*_)).pow d).of_left (freq_nonneg _) ?_
  have k : ∀ j, freq (Q j) ≤ s/w + 1/n := fun j => (knot_occ hn hw hs (x j)).1
  rw [freq_pi Q]
  simpa using prod_le_prod (s := univ) (fun j _ => freq_nonneg (Q j)) (fun j _ => k j)

theorem knotOccClose (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (he₀ : 0 ≤ e) (he₁ : e ≤ 1)
    (he : 1/(n:ℝ) ≤ e/2 * (s/w)) {x : Fin d → ℝ} (hx : ∀ j, |x j| + s/2 ≤ w/2) :
    Close (d*e) (freq (fun i : Pad d n => ∀ j, |knot w (i j) - x j| ≤ s/2)) ((s/w)^d) := by
  refine ⟨knotOccUp hn hw hs (by (set_option backward.isDefEq.respectTransparency false in
                                  let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q5 := fun (q2 : @LE.le ℝ _ 0 ((Nat.cast n)⁻¹)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q2
                                  have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast n)
                                  let q8 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
                                  have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q10 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                  have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q9) q10
                                  have q13 := fun (q6 : @LT.lt ℝ _ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q6
                                  have q14 := @RankCircuits.Cash.Rules.inv_rule ℝ q3 (Nat.cast n)
                                  have q16 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                  have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q16
                                  have q18 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                  have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q7 q17 q18
                                  have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 (@RankCircuits.Cash.Rules.natNonneg ℝ q3 n)
                                  have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q23 := fun (q15 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) => have q22 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q15 q20 q21 :);
                                    (RankCircuits.Cash.Proof.hfalse q22 :)
                                  have q24 := Or.resolve_right (Or.imp q5 q13 (And.left q14)) q23
                                  have q25 := @RankCircuits.Cash.Rules.div_rule ℝ q3 1 (Nat.cast n)
                                  have q26 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((Nat.cast n)⁻¹)
                                  have q27 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                  have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                  have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q26 q28
                                  have q30 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                  have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s _ _ _ 1 q30) rfl
                                  have q32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (w⁻¹)) q31
                                  have q33 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 s w) q32
                                  have q34 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                  have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL e _ _ _ 1 q34) rfl
                                  have q36 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e) q33 q35
                                  have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e 1 (RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps))) (⟨1, 0, 0⟩)
                                    (⟨0, 1, 0⟩) rfl
                                  have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q25 q29) (RankCircuits.Cash.Proof.normNeg _ _ _ q36 q37) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                  have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  have q41 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                  have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q41 rfl
                                  have q43 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q42
                                  have q44 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps)
                                  have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q44 rfl
                                  have q46 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e) q43 q45
                                  have q47 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 e 2) q46
                                  have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preL e _ _ _ 1 q34) rfl
                                  have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q47 q33 q48
                                  have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q51 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q25 q29) q50
                                  have q52 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre e 1 (RankCircuits.Cash.Proof.pre s 1
                                    (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                  have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q49 q51 q52
                                  have q54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q53 he
                                  have q55 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                  have q56 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                  have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q56 rfl
                                  have q58 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre e 1 (RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)))
                                  have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q58 (@Eq.refl Bool true)
                                  have q60 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e 1 (RankCircuits.Cash.Proof.pre s 1
                                    (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                  have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q57 q60
                                  have q62 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q54 q55 q61
                                  have q63 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e 1 (RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps))) (⟨0, 1, 0⟩)
                                    (⟨1, 0, 0⟩) rfl
                                  have q65 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                  have q66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q63 q65
                                  have q69 := fun (q1 : ¬1 / Nat.cast n ≤ e * (s / w)) => have q39 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                    have q67 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q39 q62 q66 :); have q68 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q24 q67 q50 :);
                                    (RankCircuits.Cash.Proof.hfalse q68 :)
                                  exact Classical.byContradiction q69)) x, ?_⟩
  let Q := fun j (i : Fin n) => |knot w i - x j| ≤ s/2
  have c : Close e (s/w - 1/n) (s/w) :=
    Close.of_abs (by positivity) he₀ he₁ (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := s / w - 1 / Nat.cast n - s / w
                                              let q3 := |q2|
                                              have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              let q7 := |q2|
                                              have q8 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                              have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s _ _ _ 1 q8) rfl
                                              have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 s) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (w⁻¹)) q9
                                              have q11 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 s w) q10
                                              have q12 := @RankCircuits.Cash.Rules.div_rule ℝ q6 1 (Nat.cast n)
                                              have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q6 ((Nat.cast n)⁻¹)
                                              let q14 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps
                                              have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q14) rfl
                                              have q16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q13 q15
                                              have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q12 q16) q17
                                              have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q11 q18 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q21 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                              have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q20) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q20 q21)
                                              have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q24 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q23
                                              have q25 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps))
                                              have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 q24 q25
                                              have q28 := fun (q5 : q7 = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q26 q5
                                              have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q31 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps))
                                              have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q30) q24 q31
                                              have q34 := fun (q29 : q7 = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q32 q29
                                              have q35 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q2)
                                              have q37 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                              have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q37 rfl
                                              have q39 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q38
                                              have q40 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre e 1 RankCircuits.Cash.Proof.eps)
                                              have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q40 rfl
                                              have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 e) q39 q41
                                              have q43 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 e 2) q42
                                              have q44 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                              have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preL e _ _ _ 1 q44) rfl
                                              have q46 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q43 q11 q45
                                              have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre e 1 (RankCircuits.Cash.Proof.pre s 1 (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps))) (⟨1, 0, 1⟩)
                                                (⟨0, 1, 1⟩) rfl
                                              have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q46 q47) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              have q52 := fun (q50 : @LE.le ℝ _ 0 ((Nat.cast n)⁻¹)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q13
                                                (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q50
                                              have q54 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast n)
                                              let q55 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
                                              have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q57 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
                                              have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q54 q56) q57
                                              have q60 := fun (q53 : @LT.lt ℝ _ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 q53
                                              have q61 := @RankCircuits.Cash.Rules.inv_rule ℝ q6 (Nat.cast n)
                                              have q63 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                              have q64 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q63
                                              have q65 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
                                              have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q54 q64 q65
                                              have q67 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q66 (@RankCircuits.Cash.Rules.natNonneg ℝ q6 n)
                                              have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q70 := fun (q62 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55)) =>
                                                have q69 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q62 q67 q68 :); (RankCircuits.Cash.Proof.hfalse q69 :)
                                              have q71 := Or.resolve_right (Or.imp q52 q60 (And.left q61)) q70
                                              have q72 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
                                              have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q14) rfl
                                              have q74 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q71 q72 q73
                                              have q75 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q46 q18 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) he
                                              have q76 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q14 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q77 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre e 1 (RankCircuits.Cash.Proof.pre s 1
                                                (RankCircuits.Cash.Proof.pre w⁻¹ 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                              have q78 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q75 q74 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q76 q77)
                                              have q84 := fun (q1 : ¬q3 ≤ e / 2 * (s / w)) => have q49 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                have q79 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 q78 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q81 := (fun (q36 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
                                                (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)))) =>
                                                have q80 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q79 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q30
                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q63) :); (RankCircuits.Cash.Proof.hfalse q80 :) :); have q82 := (Or.resolve_left (Or.imp q28 q34 (And.right (And.right q35))) q81 :);
                                                have q83 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q82 (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ _ _ q49 q75 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q17
                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q63) :); (RankCircuits.Cash.Proof.hfalse q83 :)
                                              exact Classical.byContradiction q84))
  refine (c.down.pow d).trans_le ?_
  rw [freq_pi Q]
  have k : ∀ j, s/w - 1/n ≤ freq (Q j) := fun j => (knot_occ hn hw hs _).2 (hx j)
  simpa using prod_le_prod (s := univ) (fun _ _ => c.up.left) (fun j _ => k j)

theorem knot_bound (hw : 0 < w) (i : Fin n) : |knot w i| ≤ w/2 :=
  (le_add_of_nonneg_right (by positivity)).trans (abs_knot_add hw i)

theorem knot_mul (a w : ℝ) (i : Fin n) : knot (a*w) i = a*knot w i := by
  unfold knot; ring

theorem knot_gap (hw : 0 < w) {i j : Fin n} (h : i < j) :
    knot w i + w/n ≤ knot w j := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
   have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3
   let q5 := RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps
   have q6 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w) q4 q6
   have q8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 hw
   let q10 : ℝ := (Nat.cast n)⁻¹
   have q12 := fun (q9 : 0 < q10) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q10)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q9
   have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast n)
   let q15 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
   have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q16) q17
   have q20 := fun (q13 : @LE.le ℝ _ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 q13
   have q21 := @RankCircuits.Cash.Rules.inv_rule ℝ q2 (Nat.cast n)
   have q22 := Or.imp q12 q20 (And.left (And.right (And.right q21)))
   have q24 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
   have q25 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
   have q26 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
   have q28 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q24 q25 q27
   let q29 : ℝ := Nat.cast j.val
   have q30 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q29) (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q32 := RankCircuits.Cash.Proof.pre q29 1 RankCircuits.Cash.Proof.eps
   have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q33 q3
   have q35 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node q29 RankCircuits.Cash.Proof.eps) _ _ q30 q34
   let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   have q37 := @RankCircuits.Cash.Proof.ajs ℝ q2 q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q38 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q36) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 q35 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q37 q38)
   have q40 := And.right (@RankCircuits.Cash.Rules.fin_bound ℝ q2 n j)
   have q41 := @RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) j.val n rfl q40
   have q42 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36
   have q44 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
   have q45 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q42 q43) q44
   have q46 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q28 (RankCircuits.Cash.Proof.certify _ _ _ _ q39 q41) q45
   have q47 := And.left (@RankCircuits.Cash.Rules.fin_bound ℝ q2 n i)
   have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q2) q3) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q47
   have q49 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast i.val)
   have q50 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q49 (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q51 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 RankCircuits.Cash.Proof.eps
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q52 q3
   have q54 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast i.val) RankCircuits.Cash.Proof.eps) _ _ q50 q53
   have q55 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q56 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51))
   have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q29) q54 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q55 q56)
   have q58 := @RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) i.val j.val rfl h
   have q59 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q48 (RankCircuits.Cash.Proof.certify _ _ _ _ q57 q58) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q52
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q60 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 q59 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q36 _ q36 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q36 _ _ q36 q31
     (@RankCircuits.Cash.Proof.azl ℝ _ q36)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q36))
   have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q63 := fun (q23 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) => have q62 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 q60 q61 :);
     (RankCircuits.Cash.Proof.hfalse q62 :)
   let q64 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
   have q65 := RankCircuits.Cash.Proof.preL w _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q64)
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   have q67 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q8 (Or.resolve_right q22 q63) q66
   let q68 := RankCircuits.Cash.Proof.pre w 1 q64
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q68) rfl
   have q70 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q51)
   have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q70) (@Eq.refl Bool true)
   have q72 := RankCircuits.Cash.Proof.preR q29 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q68)
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   let q74 := RankCircuits.Cash.Proof.pre q29 1 q68
   let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74
   let q76 := RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre q10 1 q51)
   have q77 := @RankCircuits.Cash.Proof.ajs ℝ q2 q75 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
   have q78 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q73 q71 q77
   have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q69 q78 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q80 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q67 (RankCircuits.Cash.Proof.certify _ _ _ _ q57 q58) q79
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q26 rfl
   have q82 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q81
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q26 rfl
   have q84 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q82 q83
   have q85 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 2) q84
   have q86 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q49 q85 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q68) rfl
   have q88 := RankCircuits.Cash.Proof.preR q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q2 q51)
   have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR w _ _ _ 1 q88) (@Eq.refl Bool true)
   have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q89 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q91 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q86 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ w _) (@RankCircuits.Cash.Proof.normMul ℝ _ w q10 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) q66)) q90
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q5) rfl
   have q93 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w) q82 q92
   have q94 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 w 2) q93
   have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q96 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q91 (RankCircuits.Cash.Proof.normNeg _ _ _ q94 q95) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q97 := @RankCircuits.Cash.Rules.div_rule ℝ q2 w (Nat.cast n)
   have q98 := Eq.trans q97 (@RankCircuits.Cash.Proof.normMul ℝ _ w q10 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w) (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) q66)
   have q99 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q68 (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
   let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   have q101 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node q100 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5)) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 1⟩ q68)
   have q102 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q96 q98 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q99 q101)
   have q103 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q29) q85 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q104 := RankCircuits.Cash.Proof.preL q29 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q68)
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   have q106 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q68) q75
   have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q105 q106
   have q108 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q103 q98 q107
   have q109 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q108 (RankCircuits.Cash.Proof.normNeg _ _ _ q94 q95) (@RankCircuits.Cash.Proof.left0 ℝ _ q75 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q75 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q68 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let q113 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q74
   have q114 := @RankCircuits.Cash.Proof.both ℝ _ q75 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q5) q113 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q5) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q111 q112 q3
   have q115 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q110 q3
   have q116 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q68 (⟨3, 0, 1⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) rfl
   let q117 := RankCircuits.Cash.Proof.node q100 q113
   have q118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q2 q100 q113) q112 (@RankCircuits.Cash.Proof.azr ℝ q2 q117)
   have q119 := @RankCircuits.Cash.Proof.aj ℝ q2 q117 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
   have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q116 q119
   have q121 := RankCircuits.Cash.Proof.normSub (knot w i + w / Nat.cast n) _ _ _ _ q102 (RankCircuits.Cash.Proof.normNeg _ _ _ q109 q115) q120
   have q124 := fun (q1 : ¬knot w i + w / Nat.cast n ≤ knot w j) => have q122 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q121 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q123 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q80 q122 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q117 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q75 q100 q113 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q76 _ _ (@Eq.refl Bool true)) q111 q3) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q68 _ _ (@Eq.refl Bool true)) q3) :); (RankCircuits.Cash.Proof.hfalse q123 :)
   exact Classical.byContradiction q124)

theorem knot_mono (hw : 0 < w) : Monotone (@knot w n) := by
  intro i j h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
   have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3
   have q5 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre w 1 RankCircuits.Cash.Proof.eps))
   have q6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w) q4 q5
   have q7 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q6 hw
   have q10 := fun (q8 : @LE.le ℝ _ 0 ((Nat.cast n)⁻¹)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q8
   have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast n)
   let q13 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q14) q15
   have q18 := fun (q11 : @LT.lt ℝ _ (Nat.cast n) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q11
   have q19 := @RankCircuits.Cash.Rules.inv_rule ℝ q2 (Nat.cast n)
   have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q3
   have q22 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
   have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q12 q21 q22
   have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 n)
   have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := fun (q20 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)) => have q26 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q20 q24 q25 :);
     (RankCircuits.Cash.Proof.hfalse q26 :)
   have q28 := Or.resolve_right (Or.imp q10 q18 (And.left q19)) q27
   have q29 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps)
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL w _ _ _ 1 q29) rfl
   have q31 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q7 q28 q30
   have q32 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (knot w i)
   have q33 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (knot w j)
   have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (knot w j) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (knot w i) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (knot w j) 1 RankCircuits.Cash.Proof.eps))
   have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q32 (RankCircuits.Cash.Proof.normNeg _ _ _ q33 q34) q35
   have q38 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q32 (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ w _) (@RankCircuits.Cash.Proof.normMul ℝ _ w _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 w)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q30)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (knot w i) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre w 1 (RankCircuits.Cash.Proof.pre (Nat.cast n)⁻¹ 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q39 q40 q3
   have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q33 (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q41) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q43 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q42 (knot_gap hw lt)
   have q46 := fun (q1 : ¬knot w i ≤ knot w j) => have q37 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q44 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q37 q43 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q45 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 q44 q40 :);
     (RankCircuits.Cash.Proof.hfalse q45 :)
   exact Classical.byContradiction q46)

end OAI.NumberTheory.EllipticRank.Geo
