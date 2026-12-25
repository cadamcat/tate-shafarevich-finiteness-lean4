-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Hold
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Target
public import OAI.NumberTheory.EllipticRank.Inv.Route.Schedule

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open Book.Play
variable {r : B.Play}

variable (s) (σ : r.Schedule)

/-- Initial budget. -/
def capital := s.base.pot + σ.mass * r.burden + σ.tank / (P.s.G : ℝ)^4

/-- Equity budget after i slow units and j fast units (k fast steps).
Add L times reset charges; subtract target (current target even on past fast steps);
allow for fees per step. -/
def allowance (i j k : ℕ) (x : State W) :=
  s.capital σ + (i * (stride P : ℝ)) * (P.s.L * s.resets r) -
    (j * (stride P : ℝ)) * s.target r x +
    (i + (k : ℝ)) * (σ.tank / (P.s.G : ℝ)^40)

/-- Error budget for rates of actual holdings; grows additively in steps. -/
def haze (i k : ℕ) :=
  (1 + (i : ℝ) + k) * (σ.tank / (P.s.G : ℝ)^60)

/-- Simulation invariant: traversal budget (and gap zero); can present holdings
within equity and rate-error budgets. Require all-hero actual holdings if i positive. -/
structure Checkpoint (i j k : ℕ) (x : State W) (c : P.Cargo) : Prop where
  close : s.base.Below ((i + (k : ℝ)) * (P.s.T : ℝ)^45) x
  gap : s.base.w.Gap 0 x.w
  holds : s.Holds x c k (s.allowance σ i j k x) (haze σ i k) (0 < i)

theorem allowance_zero (x : State W) :
    s.allowance σ 0 0 0 x = s.capital σ := by simp [allowance]

/-- Retroactive target updates can only relax allowance. -/
theorem allowance_mono (i j k) {x y : State W} (n : s.Near x) (g : x.w.Gap 0 y.w) :
    s.allowance σ i j k x ≤ s.allowance σ i j k y :=
  add_le_add (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (n.target_anti g r)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) le_rfl

abbrev slow (fast : Bool) (i : ℕ) := i + if fast then 0 else 1
abbrev many (fast : Bool) (m j : ℕ) := j + if fast then m else 0
abbrev count (fast : Bool) (k : ℕ) := k + if fast then 1 else 0

theorem count_inc (fast i k) : slow fast i + count fast k = i + k + 1 := by
  cases fast <;> simp [slow,count] <;> omega

theorem haze_step (fast i k) :
    haze σ (slow fast i) (count fast k) = haze σ i k + σ.tank / (P.s.G : ℝ)^60 := by
  cases fast <;> simp only [slow,count,Bool.false_eq_true,↓reduceIte,haze] <;> (first
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 : ℝ := Nat.cast P.s.G ^ 60
                                                                                   let q3 := Schedule.tank σ / q2
                                                                                   let q4 := (1 + Nat.cast (i + 1) + Nat.cast (k + 0)) * q3
                                                                                   let q5 := (1 + Nat.cast i + Nat.cast k) * q3 + q3
                                                                                   let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                   have q8 := @RankCircuits.Cash.Rules.div_rule ℝ q7 (Schedule.tank σ) q2
                                                                                   have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Schedule.tank σ)
                                                                                   let q10 := RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                                   have q11 := RankCircuits.Cash.Proof.preL (Schedule.tank σ) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q10)
                                                                                   have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                                                                   have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q2⁻¹)) q12
                                                                                   let q14 := RankCircuits.Cash.Proof.pre (Schedule.tank σ) 1 q10
                                                                                   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q14) (@Eq.refl Bool true)
                                                                                   have q16 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q14)
                                                                                   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                                                                                   let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                                                   let q19 := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 q14
                                                                                   let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                                                                   have q21 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@RankCircuits.Cash.Proof.aj ℝ q7 q18 q20)
                                                                                   have q22 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q14)
                                                                                   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
                                                                                   let q24 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q14
                                                                                   let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                                                   have q26 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.node q18 q20) q25
                                                                                   have q27 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q21 q23 q26
                                                                                   have q28 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (Eq.trans q8 q13) q27
                                                                                   have q29 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q30 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q14
                                                                                   have q31 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.aj ℝ q7 q30 q20)
                                                                                   let q32 := RankCircuits.Cash.Proof.node q30 q20
                                                                                   have q33 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.aj ℝ q7 q25 q32)
                                                                                   have q34 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q28 (Eq.trans q8 q13) q33
                                                                                   have q35 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q7 i 1) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                                                     (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                                                                                   have q36 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q37 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                     (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q38 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q35 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q36 q37)
                                                                                   have q39 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast k)
                                                                                   have q40 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                     (Nat.cast k) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q41 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normNatZero ℝ q7) q40
                                                                                   have q42 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q7 k 0) q41
                                                                                   have q43 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q38 q42 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q14) rfl
                                                                                   have q45 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                     (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)) q18 q30 q20 q32 q44 q17 (@RankCircuits.Cash.Proof.aj ℝ q7 q30 q20)
                                                                                   have q46 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                     (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)) q18 q32 q25 (RankCircuits.Cash.Proof.node q25 q32) q45 q23
                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ q7 q32 q25)
                                                                                   have q47 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q43 (Eq.trans q8 q13) q46
                                                                                   have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q49 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
                                                                                   have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q52 := @RankCircuits.Cash.Proof.both ℝ _ q30 q20 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q14) (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q19) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q50 q51 q49
                                                                                   have q53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q48 q52 q49
                                                                                   have q54 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 (RankCircuits.Cash.Proof.normNeg _ _ _ q47 q53) q53
                                                                                   have q55 := fun (q6 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q4 q5) => RankCircuits.Cash.Proof.certify _ _ _ _ q54 q6
                                                                                   have q58 := fun (q56 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q5 q4) => RankCircuits.Cash.Proof.certify _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normSub ℝ _ q4 q5 _ _ _ q47 (@RankCircuits.Cash.Proof.normNeg ℝ _ q5 _ _ q34 q53) q53) q56
                                                                                   have q61 := fun (q60 : RankCircuits.Cash.Proof.Holds (K := ℝ) RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.z) =>
                                                                                     RankCircuits.Cash.Proof.hfalse q60
                                                                                   have q62 := fun (q1 : ¬q4 = q5) => have q59 := (Or.imp q55 q58 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q59 q61 q61 :)
                                                                                   exact Classical.byContradiction q62)
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 : ℝ := Nat.cast P.s.G ^ 60
                                                                                   let q3 := Schedule.tank σ / q2
                                                                                   let q4 := (1 + Nat.cast (i + 0) + Nat.cast (k + 1)) * q3
                                                                                   let q5 := (1 + Nat.cast i + Nat.cast k) * q3 + q3
                                                                                   let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                   have q8 := @RankCircuits.Cash.Rules.div_rule ℝ q7 (Schedule.tank σ) q2
                                                                                   have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Schedule.tank σ)
                                                                                   let q10 := RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                                   have q11 := RankCircuits.Cash.Proof.preL (Schedule.tank σ) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q10)
                                                                                   have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                                                                   have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q2⁻¹)) q12
                                                                                   let q14 := RankCircuits.Cash.Proof.pre (Schedule.tank σ) 1 q10
                                                                                   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q14) (@Eq.refl Bool true)
                                                                                   have q16 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q14)
                                                                                   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                                                                                   let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                                                   let q19 := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 q14
                                                                                   let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                                                                   have q21 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@RankCircuits.Cash.Proof.aj ℝ q7 q18 q20)
                                                                                   have q22 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q14)
                                                                                   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
                                                                                   let q24 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q14
                                                                                   let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                                                   have q26 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.node q18 q20) q25
                                                                                   have q27 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q21 q23 q26
                                                                                   have q28 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (Eq.trans q8 q13) q27
                                                                                   have q29 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   let q30 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q14
                                                                                   have q31 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.aj ℝ q7 q30 q20)
                                                                                   let q32 := RankCircuits.Cash.Proof.node q30 q20
                                                                                   have q33 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.aj ℝ q7 q25 q32)
                                                                                   have q34 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q28 (Eq.trans q8 q13) q33
                                                                                   have q35 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast i)
                                                                                   let q36 : ℝ := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)
                                                                                   have q37 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.normNatZero ℝ q7) (@RankCircuits.Cash.Proof.azr ℝ q7 q36)
                                                                                   have q38 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q7 i 0) q37
                                                                                   have q39 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36
                                                                                   have q40 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q38 q39
                                                                                   have q41 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q7 k 1) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                                                     (@RankCircuits.Cash.Proof.normNat ℝ _ 1) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                                                                                   have q42 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                   have q43 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36
                                                                                   have q44 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps))
                                                                                   have q45 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q42 q43) q44
                                                                                   have q46 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q40 q41 q45
                                                                                   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q14) rfl
                                                                                   have q48 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36 q18 q30 q20 q32 q47 q17
                                                                                     (@RankCircuits.Cash.Proof.aj ℝ q7 q30 q20)
                                                                                   have q49 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q36)
                                                                                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)) q18 q32 q25
                                                                                     (RankCircuits.Cash.Proof.node q25 q32) q48 q23 (@RankCircuits.Cash.Proof.ajs ℝ q7 q32 q25)
                                                                                   have q50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q46 (Eq.trans q8 q13) q49
                                                                                   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q52 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
                                                                                   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                   have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                   have q55 := @RankCircuits.Cash.Proof.both ℝ _ q30 q20 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q14) (RankCircuits.Cash.Proof.leaf
                                                                                     ⟨0, 1, 0⟩ q19) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q53 q54 q52
                                                                                   have q56 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q51 q55 q52
                                                                                   have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 (RankCircuits.Cash.Proof.normNeg _ _ _ q50 q56) q56
                                                                                   have q58 := fun (q6 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q4 q5) => RankCircuits.Cash.Proof.certify _ _ _ _ q57 q6
                                                                                   have q61 := fun (q59 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q5 q4) => RankCircuits.Cash.Proof.certify _ _ _ _
                                                                                     (@RankCircuits.Cash.Proof.normSub ℝ _ q4 q5 _ _ _ q50 (@RankCircuits.Cash.Proof.normNeg ℝ _ q5 _ _ q34 q56) q56) q59
                                                                                   have q64 := fun (q63 : RankCircuits.Cash.Proof.Holds (K := ℝ) RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.z) =>
                                                                                     RankCircuits.Cash.Proof.hfalse q63
                                                                                   have q65 := fun (q1 : ¬q4 = q5) => have q62 := (Or.imp q58 q61 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q62 q64 q64 :)
                                                                                   exact Classical.byContradiction q65))

theorem allowance_step (fast : Bool) (i j k m : ℕ) (x : State W)
    (one : fast = false → m = 1) :
    s.allowance σ (slow fast i) (many fast m j) (count fast k) x =
      s.allowance σ i j k x +
      P.s.L * (if fast then 0 else ((m * stride P : ℕ) : ℝ) * s.resets r) -
      (if fast then ((m * stride P : ℕ) : ℝ) * s.target r x else 0) +
      σ.tank / (P.s.G : ℝ)^40 := by
  cases fast
  · rw [one rfl]; simp [slow,many,count,allowance]; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : ℝ := Nat.cast (Scale.T P.s) ^ 12 * Nat.cast P.s.l
                                                     let q3 := P.s.L
                                                     let q4 := Nat.cast j * q2 * target s r x
                                                     let q5 : ℝ := Nat.cast P.s.G ^ 40
                                                     let q6 := Schedule.tank σ / q5
                                                     let q7 := capital s σ + (Nat.cast i + 1) * q2 * (q3 * resets s r) - q4 + (Nat.cast i + 1 + Nat.cast k) * q6
                                                     let q8 := capital s σ + Nat.cast i * q2 * (q3 * resets s r) - q4 + (Nat.cast i + Nat.cast k) * q6 + q3 * (q2 * resets s r) + q6
                                                     let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (capital s σ)
                                                     have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast i)
                                                     have q13 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
                                                     let q14 : ℝ := Nat.cast (Scale.T P.s)
                                                     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
                                                     have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
                                                     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 1 q13) rfl
                                                     have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q14) q17
                                                     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 3 3 q13) rfl
                                                     have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                     have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 6 6 q13) rfl
                                                     have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                                     let q23 : ℝ := Nat.cast P.s.l
                                                     have q24 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre q14 12 RankCircuits.Cash.Proof.eps)
                                                     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q23 _ _ _ 1 q24) rfl
                                                     have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q23) q25
                                                     have q27 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)
                                                     have q28 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (RankCircuits.Cash.Proof.preR q14 _ _ _ 12 q27)
                                                     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
                                                     have q30 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q12 q26 q29
                                                     have q31 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (resets s r)
                                                     let q32 := RankCircuits.Cash.Proof.pre (resets s r) 1 RankCircuits.Cash.Proof.eps
                                                     have q33 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q32)
                                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                     have q35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q31 q34
                                                     have q36 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q32)
                                                     have q37 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (RankCircuits.Cash.Proof.preL q14 _ _ _ 12 q36)
                                                     have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q37) rfl
                                                     have q39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q30 q35 q38
                                                     have q40 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q11 q39 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                     have q41 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast j)
                                                     have q42 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast j) 1 RankCircuits.Cash.Proof.eps)
                                                     have q43 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (RankCircuits.Cash.Proof.preR q14 _ _ _ 12 q42)
                                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
                                                     have q45 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q41 q26 q44
                                                     have q46 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (target s r x)
                                                     have q47 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre (target s r x) 1 RankCircuits.Cash.Proof.eps)
                                                     have q48 := RankCircuits.Cash.Proof.preL (Nat.cast j) _ _ _ 1 q47
                                                     have q49 := RankCircuits.Cash.Proof.preL q23 _ _ _ 1 (RankCircuits.Cash.Proof.preL q14 _ _ _ 12 q48)
                                                     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                                     have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q45 q46 q50
                                                     let q52 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q14 12 (RankCircuits.Cash.Proof.pre (Nat.cast j) 1 (RankCircuits.Cash.Proof.pre
                                                       (target s r x) 1 RankCircuits.Cash.Proof.eps)))
                                                     have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q54 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q53) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                     have q55 := @RankCircuits.Cash.Rules.div_rule ℝ q10 (Schedule.tank σ) q5
                                                     have q56 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Schedule.tank σ)
                                                     let q57 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                     have q58 := RankCircuits.Cash.Proof.preL (Schedule.tank σ) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q57)
                                                     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 (@Eq.refl Bool true)
                                                     have q60 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q5⁻¹)) q59
                                                     let q61 := RankCircuits.Cash.Proof.pre (Schedule.tank σ) 1 q57
                                                     have q62 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q61)
                                                     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 (@Eq.refl Bool true)
                                                     have q64 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q61)
                                                     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 (@Eq.refl Bool true)
                                                     let q66 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q61
                                                     let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                                     let q68 := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 q61
                                                     let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                                     have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q65 (@RankCircuits.Cash.Proof.ajs ℝ q10 q67 q69)
                                                     have q71 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                                                       (Eq.trans q55 q60) q70
                                                     have q72 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q54 q71 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q69 q67 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q69)
                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q67 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q67) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q23 _ q32 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q14 _ q32 q32 12
                                                       (@RankCircuits.Cash.Proof.epsL ℝ q10 q32))) rfl
                                                     have q74 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q26 q31 q73
                                                     let q75 := RankCircuits.Cash.Proof.pre q14 12 q32
                                                     have q76 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q75)
                                                     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q23 _ _ _ 1 q76) (@Eq.refl Bool true)
                                                     have q78 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q74 q77
                                                     have q79 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q72 q78 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                     let q80 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q14 12 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 q32)))
                                                     let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80
                                                     let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                                     let q83 := RankCircuits.Cash.Proof.node q81 q82
                                                     have q84 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q81 q82) (@RankCircuits.Cash.Proof.aj ℝ q10 q83 q67)
                                                     let q85 := RankCircuits.Cash.Proof.node q83 q67
                                                     let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                                     have q87 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.aj ℝ q10 q85 q86)
                                                     let q88 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q3 1 q75)
                                                     let q89 := RankCircuits.Cash.Proof.pre (capital s σ) 1 RankCircuits.Cash.Proof.eps
                                                     have q90 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                       ⟨1, 0, 0⟩ q89) q69)) (RankCircuits.Cash.Proof.node q85 q86)
                                                     have q91 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q79 (Eq.trans q55 q60) (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q87 q90)
                                                     have q92 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps))
                                                       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                     have q93 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normOne ℝ q10) q92
                                                     let q94 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q14 12 RankCircuits.Cash.Proof.eps)
                                                     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q94) (@Eq.refl Bool true)
                                                     have q96 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q23 1
                                                       (RankCircuits.Cash.Proof.pre q14 12 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps))))
                                                     have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q29 q96
                                                     have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q93 q26 q97
                                                     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q23 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ q32 q75 1
                                                       (@RankCircuits.Cash.Proof.preL ℝ _ q14 _ q32 q32 12 (@RankCircuits.Cash.Proof.epsL ℝ q10 q32)))) rfl
                                                     have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q38 (@RankCircuits.Cash.Proof.aj ℝ _ _ q81)
                                                     have q101 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q98 q35 q100
                                                     have q102 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q11 q101 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q81 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q81))
                                                     have q103 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q102 (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q53) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q81 q86 _ _
                                                       (@RankCircuits.Cash.Proof.aj ℝ _ q81 q86) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                     have q104 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast k)
                                                     have q105 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q93 q104 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q61) rfl
                                                     let q107 := RankCircuits.Cash.Proof.node q82 q67
                                                     have q108 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                       (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)) q82 q82 q67 q107 q106 q63 (@RankCircuits.Cash.Proof.aj ℝ q10 q82 q67)
                                                     have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q65 (@RankCircuits.Cash.Proof.ajs ℝ q10 q107 q69)
                                                     have q110 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q105 (Eq.trans q55 q60) q109
                                                     have q111 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q103 q110 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q69 q107 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q69 _ _
                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q69) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q81 q86 q107 q85 _
                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q82 q67 q81 q83 q85 (@RankCircuits.Cash.Proof.aj ℝ q10 q81 q82) (@RankCircuits.Cash.Proof.aj ℝ q10 q83 q67))
                                                       (@RankCircuits.Cash.Proof.aj ℝ q10 q85 q86)) q90)
                                                     have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q113 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
                                                     have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q117 := @RankCircuits.Cash.Proof.both ℝ _ q81 q82 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80) (RankCircuits.Cash.Proof.leaf
                                                       ⟨0, 1, 0⟩ q61) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q115 q116 q113
                                                     have q118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q117 q114 q113
                                                     have q119 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q112 q113
                                                     have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q123 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89) q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (RankCircuits.Cash.Proof.leaf
                                                       ⟨0, 1, 0⟩ q68) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q121 q122 q113
                                                     have q124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q120 q123 q113
                                                     have q125 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q119 q113
                                                     have q126 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q91 (RankCircuits.Cash.Proof.normNeg _ _ _ q111 q125) q125
                                                     have q127 := fun (q9 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q7 q8) => RankCircuits.Cash.Proof.certify _ _ _ _ q126 q9
                                                     have q130 := fun (q128 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q8 q7) => RankCircuits.Cash.Proof.certify _ _ _ _
                                                       (@RankCircuits.Cash.Proof.normSub ℝ _ q7 q8 _ _ _ q111 (@RankCircuits.Cash.Proof.normNeg ℝ _ q8 _ _ q91 q125) q125) q128
                                                     have q133 := fun (q132 : RankCircuits.Cash.Proof.Holds (K := ℝ) RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.z) => RankCircuits.Cash.Proof.hfalse q132
                                                     have q134 := fun (q1 : ¬q7 = q8) => have q131 := (Or.imp q127 q130 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q131 q133 q133 :)
                                                     exact Classical.byContradiction q134)
  · simp [slow,many,count,allowance]; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : ℝ := Nat.cast (Scale.T P.s) ^ 12 * Nat.cast P.s.l
                                       let q3 := P.s.L
                                       let q4 := capital s σ + Nat.cast i * q2 * (q3 * resets s r)
                                       let q5 := target s r x
                                       let q6 : ℝ := Nat.cast P.s.G ^ 40
                                       let q7 := Schedule.tank σ / q6
                                       let q8 := q4 - (Nat.cast j + Nat.cast m) * q2 * q5 + (Nat.cast i + (Nat.cast k + 1)) * q7
                                       let q9 := q4 - Nat.cast j * q2 * q5 + (Nat.cast i + Nat.cast k) * q7 - Nat.cast m * q2 * q5 + q7
                                       let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (capital s σ)
                                       have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast i)
                                       have q14 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                       let q15 : ℝ := Nat.cast (Scale.T P.s)
                                       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 1 1 q14) rfl
                                       have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q16
                                       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 2 1 q14) rfl
                                       have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q15) q18
                                       have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 3 3 q14) rfl
                                       have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                       have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 6 6 q14) rfl
                                       have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                       let q24 : ℝ := Nat.cast P.s.l
                                       have q25 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q15 12 RankCircuits.Cash.Proof.eps)
                                       have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q25) rfl
                                       have q27 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q24) q26
                                       have q28 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)
                                       have q29 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (RankCircuits.Cash.Proof.preR q15 _ _ _ 12 q28)
                                       have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                                       have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q13 q27 q30
                                       have q32 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (resets s r)
                                       have q33 := @RankCircuits.Cash.Proof.epsL ℝ q11 (RankCircuits.Cash.Proof.pre (resets s r) 1 RankCircuits.Cash.Proof.eps)
                                       have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q33) rfl
                                       have q35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q3) q32 q34
                                       have q36 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 q33
                                       have q37 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (RankCircuits.Cash.Proof.preL q15 _ _ _ 12 q36)
                                       have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q37) rfl
                                       have q39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q31 q35 q38
                                       have q40 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 q39 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q41 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast j)
                                       have q42 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast j) 1 RankCircuits.Cash.Proof.eps)
                                       have q43 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (RankCircuits.Cash.Proof.preR q15 _ _ _ 12 q42)
                                       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
                                       have q45 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q41 q27 q44
                                       let q46 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                       have q47 := RankCircuits.Cash.Proof.preL (Nat.cast j) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q46)
                                       have q48 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (RankCircuits.Cash.Proof.preL q15 _ _ _ 12 q47)
                                       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                       have q50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q5) q49
                                       let q51 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q15 12 (RankCircuits.Cash.Proof.pre (Nat.cast j) 1 q46))
                                       have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q50 q52) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q54 := @RankCircuits.Cash.Rules.div_rule ℝ q11 (Schedule.tank σ) q6
                                       have q55 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Schedule.tank σ)
                                       let q56 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
                                       have q57 := RankCircuits.Cash.Proof.preL (Schedule.tank σ) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q56)
                                       have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
                                       have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.normAtom ℝ q11 (q6⁻¹)) q58
                                       let q60 := RankCircuits.Cash.Proof.pre (Schedule.tank σ) 1 q56
                                       have q61 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q60)
                                       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 (@Eq.refl Bool true)
                                       have q63 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q60)
                                       have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
                                       let q65 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q60
                                       let q66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                                       let q67 := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 q60
                                       let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                       have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q64 (@RankCircuits.Cash.Proof.aj ℝ q11 q66 q68)
                                       have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
                                         (Eq.trans q54 q59) q69
                                       have q71 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q53 q70 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q66 q68 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q66) (@RankCircuits.Cash.Proof.aj ℝ _ _ q68)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q72 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast m)
                                       have q73 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps)
                                       have q74 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (RankCircuits.Cash.Proof.preR q15 _ _ _ 12 q73)
                                       have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 (@Eq.refl Bool true)
                                       have q76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q72 q27 q75
                                       have q77 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q11 q46)
                                       have q78 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (RankCircuits.Cash.Proof.preL q15 _ _ _ 12 q77)
                                       have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 (@Eq.refl Bool true)
                                       have q80 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q76 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q5) q79
                                       let q81 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q15 12 (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 q46))
                                       have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q71 (RankCircuits.Cash.Proof.normNeg _ _ _ q80 q82) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q66 _ _ _ _
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q66 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q84 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q83 (Eq.trans q54 q59) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q85 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q41 q72
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q27 (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q75 q44 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (@RankCircuits.Cash.Proof.normAtom ℝ q11 q5)
                                         (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q79 q49 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q86 := RankCircuits.Cash.Proof.normNeg _ _ _ q85 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q82 q52 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                       have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 q86 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q88 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast k)
                                       have q89 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q90 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.normOne ℝ q11) q89
                                       have q91 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)))
                                       have q92 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q13 q90 q91
                                       have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q11 q60) rfl
                                       let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                                       have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q93 q62 (@RankCircuits.Cash.Proof.ajs ℝ q11 q94 q66)
                                       have q96 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.node q66 q94) q68
                                       have q97 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q64 q96
                                       have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q92 (Eq.trans q54 q59) q97
                                       have q99 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q87 q98 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q68 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q66 q94 _ _ _
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ q66) (@RankCircuits.Cash.Proof.aj ℝ _ _ q94) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q68) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                       have q100 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
                                       have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q103 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) q66 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q65) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q101 q102 q100
                                       have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (capital s σ) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q106 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (capital s σ) 1 RankCircuits.Cash.Proof.eps)) q94 (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (capital s σ) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ q60) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q104 q105 q100
                                       have q107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q103 q106 q100
                                       have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q15 12 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1
                                         (RankCircuits.Cash.Proof.pre (resets s r) 1 RankCircuits.Cash.Proof.eps))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q111 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q110 q109 q100
                                       have q112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q108 q100
                                       have q113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q107 q112 q100
                                       have q114 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q84 (RankCircuits.Cash.Proof.normNeg _ _ _ q99 q113) q113
                                       have q115 := fun (q10 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q8 q9) => RankCircuits.Cash.Proof.certify _ _ _ _ q114 q10
                                       have q118 := fun (q116 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q9 q8) => RankCircuits.Cash.Proof.certify _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q8 q9 _ _ _ q99
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ q9 _ _ q84 q113) q113) q116
                                       have q121 := fun (q120 : RankCircuits.Cash.Proof.Holds (K := ℝ) RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.z) => RankCircuits.Cash.Proof.hfalse q120
                                       have q122 := fun (q1 : ¬q8 = q9) => have q119 := (Or.imp q115 q118 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q119 q121 q121 :)
                                       exact Classical.byContradiction q122)

set_option maxHeartbeats 4000000 in
/-- Final allowance leaves definite shortfall after accounting for predicted cash. -/
theorem shortfall (x : State W) :
    s.allowance σ σ.units σ.units σ.runs x ≤
      s.base.pot + σ.mass * s.proceeds r x - σ.tank / (P.s.G : ℝ)^3 := by
  have h : ((σ.units : ℝ) + σ.runs) * σ.tank ≤ (P.s.G : ℝ)^10 * σ.tank := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast σ.units
     let q3 : ℝ := Nat.cast σ.runs
     let q4 := Schedule.tank σ
     let q5 : ℝ := Nat.cast P.s.G
     let q6 := q5 ^ 10 * q4
     have q7 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q7
     have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q11 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q10 q11) (Grains.Proof.head _ _ _ _ q12)
     have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q12))
     have q15 := Grains.Proof.pre_pos _ 12 _ q14 Grains.Proof.eps_pos
     let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q17 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
     let q18 : ℝ := Nat.cast (Scale.T P.s)
     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 1 1 q17) rfl
     have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q19
     have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 2 1 q17) rfl
     have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q18) q21
     have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 3 3 q17) rfl
     have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 6 6 q17) rfl
     have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
     let q27 := RankCircuits.Cash.Proof.pre q18 12 RankCircuits.Cash.Proof.eps
     have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q28) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q30 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q29 (@Schedule.tank_ge P B r σ)
     have q31 := Grains.Proof.step _ _ _ q10 q11 9 10 _ 1 _ _ (Grains.Proof.nil q5) rfl
     let q32 := RankCircuits.Cash.Proof.pre q5 9 RankCircuits.Cash.Proof.eps
     let q33 := RankCircuits.Cash.Proof.pre q5 10 RankCircuits.Cash.Proof.eps
     have q34 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q32 q33 q31 rfl
     have q35 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q32 q33 q34 rfl
     have q36 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q7 0 0 _ 1024 q32 q33 q35 rfl
     let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     have q38 := Grains.Proof.repay 1000000 1024 13 q32 q33 (RankCircuits.Cash.Proof.node q37 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q32))
       (Grains.Proof.b_one 1000000 rfl) q36 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q39 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q33) rfl
     have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q32) rfl
     let q42 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q33
     let q43 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
     have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@RankCircuits.Cash.Proof.aj ℝ q16 q42 q43)
     have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 q39 q44
     have q46 := Grains.Proof.step _ _ _ q10 q11 0 10 _ 10 _ _ (Grains.Proof.nil q5) rfl
     have q47 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 320 RankCircuits.Cash.Proof.eps q33 q46 rfl
     have q48 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 2 0 _ 10238 RankCircuits.Cash.Proof.eps q33 q47 rfl
     let q49 : ℝ := Nat.cast P.s.l
     let q50 := RankCircuits.Cash.Proof.pre q49 2 RankCircuits.Cash.Proof.eps
     have q51 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q7 0 0 _ 10238 q50 q33 q48 rfl
     have q52 := Grains.Proof.repay 1000000 10238 13 q50 q33 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q50) q37)
       (Grains.Proof.b_one 1000000 rfl) q51 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q37)
     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q50) rfl
     let q54 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
     have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q40 (@RankCircuits.Cash.Proof.aj ℝ q16 q54 q42)
     have q56 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q52 q39 q55
     have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q33 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q33
     have q59 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.aj ℝ q16 q54 q58)
     have q60 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q54 q58) q43
     have q61 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q45 q56 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q59 q60)
     have q62 := Grains.Proof.pre_pos _ 10 _ (Grains.Proof.lower _ _ _ q10 q11) Grains.Proof.eps_pos
     have q63 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q62 rfl
     have q64 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q33 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q65 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q64 (@RankCircuits.Cash.Proof.aj ℝ q16 q54 q37)
     have q66 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q54 q37) q43
     have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q61 q63 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q65 q66)
     have q68 := RankCircuits.Cash.Proof.preR q49 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q16 q27)
     have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q68 rfl
     have q70 := RankCircuits.Cash.Proof.preR q5 _ _ _ 10 (@RankCircuits.Cash.Proof.epsR ℝ q16 q27)
     have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q70 rfl
     let q72 := RankCircuits.Cash.Proof.pre q49 2 q27
     let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72
     let q74 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 10 q27)
     have q75 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q69 q71 (@RankCircuits.Cash.Proof.aj ℝ q16 q73 q74)
     let q76 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q77 := RankCircuits.Cash.Proof.preR q49 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q16 q76)
     have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q77 rfl
     have q79 := RankCircuits.Cash.Proof.preR q5 _ _ _ 10 (@RankCircuits.Cash.Proof.epsR ℝ q16 q76)
     have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
     let q81 := RankCircuits.Cash.Proof.pre q49 2 q76
     let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81
     let q83 := RankCircuits.Cash.Proof.pre q5 10 q76
     let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
     have q85 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q78 q80 (@RankCircuits.Cash.Proof.ajs ℝ q16 q82 q84)
     have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q85 (@RankCircuits.Cash.Proof.both ℝ _ q73 q74 q84 q82 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q73 q84) (@RankCircuits.Cash.Proof.ajs ℝ _ q74 q82)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q87 := RankCircuits.Cash.Proof.preR q5 _ _ _ 9 (@RankCircuits.Cash.Proof.epsR ℝ q16 q27)
     have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q87 rfl
     have q89 := RankCircuits.Cash.Proof.preR q5 _ _ _ 9 (@RankCircuits.Cash.Proof.epsR ℝ q16 q76)
     have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
     let q91 := RankCircuits.Cash.Proof.pre q5 9 q27
     let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
     let q93 := RankCircuits.Cash.Proof.pre q5 9 q76
     let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93
     have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q90 (@RankCircuits.Cash.Proof.ajs ℝ q16 q92 q94)
     let q96 := RankCircuits.Cash.Proof.node q82 q74
     let q97 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q84 q73) q96
     let q98 := RankCircuits.Cash.Proof.node q94 q92
     have q99 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q86 q95 (@RankCircuits.Cash.Proof.aj ℝ q16 q97 q98)
     have q100 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 q67 q99
     have q101 := Grains.Proof.pre_pos _ 2 _ q9 Grains.Proof.eps_pos
     have q102 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q16 σ.runs)
     let q103 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q104 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q103)
     have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
     let q106 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q107 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q106)
     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
     let q109 := RankCircuits.Cash.Proof.pre q4 1 q103
     let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q109
     let q111 := RankCircuits.Cash.Proof.pre q4 1 q106
     let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
     have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q108 (@RankCircuits.Cash.Proof.aj ℝ q16 q110 q112)
     have q114 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q2 q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
       (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q113
     have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q17) rfl
     have q116 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5))
       (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q5 _ _ _ 1 1 q17) rfl)) q115
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 1 q17) rfl
     have q118 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q116 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) q117
     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 5 5 q17) rfl
     have q120 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q118 q119
     have q121 := RankCircuits.Cash.Proof.preL q5 _ _ _ 10 (@RankCircuits.Cash.Proof.epsL ℝ q16 q76)
     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
     have q123 := @RankCircuits.Cash.Proof.normMul ℝ _ (q5 ^ 10) q4 q37 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76) q84 q120 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q4) q122
     have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83
     have q126 := @RankCircuits.Cash.Proof.normNeg ℝ _ q6 q84 q125 q123 q124
     have q127 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q114 q126 (@RankCircuits.Cash.Proof.left0 ℝ _ q110 q112 q125 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q110 q125) (@RankCircuits.Cash.Proof.aj ℝ _ _ q112))
     have q129 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q17)
     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 10 q104) rfl
     let q132 := RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
     let q133 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q132
     let q134 := RankCircuits.Cash.Proof.pre q5 10 q109
     let q135 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q134
     have q136 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q130 q131 (@RankCircuits.Cash.Proof.ajs ℝ q16 q133 q135)
     have q137 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q103)
     have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 1 q137) (@Eq.refl Bool true)
     let q139 := RankCircuits.Cash.Proof.node q135 q133
     let q140 := RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q2 1 q103)
     let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q140
     have q142 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q136 q138 (@RankCircuits.Cash.Proof.aj ℝ q16 q139 q141)
     have q144 := @RankCircuits.Cash.Rules.castNatPow ℝ q16 P.s.l 2
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q49 _ _ _ 1 1 q17) rfl
     have q146 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q49 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q49)) q145
     have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q148 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q147
     let q149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
     have q150 := @RankCircuits.Cash.Proof.aj ℝ q16 q149 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103)
     have q151 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q144 q146) q148 q150
     have q152 := @RankCircuits.Cash.Proof.sendCmp ℝ q16 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge σ.runs (P.s.l ^ 2) (@Schedule.runs_le P B r σ)
     have q153 := RankCircuits.Cash.Proof.certify _ _ _ _ q151 q152
     have q154 := @RankCircuits.Cash.Proof.preL ℝ _ q49 RankCircuits.Cash.Proof.eps q109 q109 2 (@RankCircuits.Cash.Proof.epsL ℝ q16 q109)
     have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 (@Eq.refl Bool true)
     have q156 := @RankCircuits.Cash.Proof.preL ℝ _ q49 RankCircuits.Cash.Proof.eps q83 q83 2 (@RankCircuits.Cash.Proof.epsL ℝ q16 q83)
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q156 (@Eq.refl Bool true)
     let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q49 2 q109)
     let q159 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q49 2 q83)
     have q160 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q155 q157 (@RankCircuits.Cash.Proof.ajs ℝ q16 q158 q159)
     have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q129 rfl
     have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 10 q104) rfl
     let q163 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q132
     let q164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134
     have q165 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q161 q162 (@RankCircuits.Cash.Proof.ajs ℝ q16 q163 q164)
     let q166 := RankCircuits.Cash.Proof.node q159 q158
     let q167 := RankCircuits.Cash.Proof.node q164 q163
     have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q165 (@RankCircuits.Cash.Proof.aj ℝ q16 q166 q167)
     have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 1 q137) rfl
     have q170 := @RankCircuits.Cash.Proof.preL ℝ _ q49 RankCircuits.Cash.Proof.eps q111 q111 2 (@RankCircuits.Cash.Proof.epsL ℝ q16 q111)
     have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 (@Eq.refl Bool true)
     let q172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q49 2 q111)
     let q173 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q140
     have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q169 (@RankCircuits.Cash.Proof.ajs ℝ q16 q172 q173)
     have q175 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q168 q174 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q179 := @RankCircuits.Cash.Proof.azl ℝ q16 RankCircuits.Cash.Proof.z
     have q180 := @RankCircuits.Cash.Proof.both ℝ _ q135 q133 q164 q163 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q177 q178 q179
     have q181 := @RankCircuits.Cash.Proof.right1 ℝ _ q166 q167 q139 RankCircuits.Cash.Proof.z q166 q180 (@RankCircuits.Cash.Proof.azr ℝ q16 q166)
     have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q183 := @RankCircuits.Cash.Proof.right0 ℝ _ q173 q172 q141 RankCircuits.Cash.Proof.z q172 q182 (@RankCircuits.Cash.Proof.azl ℝ q16 q172)
     have q184 := @RankCircuits.Cash.Proof.both ℝ _ q139 q141 (RankCircuits.Cash.Proof.node q166 q167) (RankCircuits.Cash.Proof.node q173 q172) q166 q172 (RankCircuits.Cash.Proof.node q166 q172) q181 q183
       (@RankCircuits.Cash.Proof.aj ℝ q16 q166 q172)
     have q187 := @RankCircuits.Cash.Rules.castNatPow ℝ q16 P.s.G 9
     have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q17) rfl
     have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q17) rfl
     have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q116 q189
     have q191 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q190 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q5) q188
     have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q193 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q192
     have q194 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q106)
     have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q187 q191) q193 q194
     have q196 := @RankCircuits.Cash.Proof.sendCmp ℝ q16 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge σ.units (P.s.G ^ 9) (@Schedule.few P B r σ)
     have q197 := RankCircuits.Cash.Proof.certify _ _ _ _ q195 q196
     have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 rfl
     have q199 := RankCircuits.Cash.Proof.preL q18 _ _ _ 12 (@RankCircuits.Cash.Proof.epsL ℝ q16 q106)
     have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q199 rfl
     let q201 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q18 12 q106)
     let q202 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91
     have q203 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q200 q198 (@RankCircuits.Cash.Proof.aj ℝ q16 q201 q202)
     have q204 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q106)
     have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q204 rfl
     have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
     let q207 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111
     let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93
     have q209 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q205 q206 (@RankCircuits.Cash.Proof.ajs ℝ q16 q207 q208)
     let q210 := RankCircuits.Cash.Proof.node q208 q201
     have q211 := @RankCircuits.Cash.Proof.aj ℝ q16 q210 (RankCircuits.Cash.Proof.node q207 q202)
     have q212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q16 q201 q208) (@RankCircuits.Cash.Proof.ajs ℝ q16 q202 q207) q211
     have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q209 q212
     have q214 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q30 q197 q213
     have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q216 := @RankCircuits.Cash.Proof.right0 ℝ _ q207 q202 q112 RankCircuits.Cash.Proof.z q202 q215 (@RankCircuits.Cash.Proof.azl ℝ q16 q202)
     let q217 := RankCircuits.Cash.Proof.node q210 q202
     have q218 := @RankCircuits.Cash.Proof.right1 ℝ _ q210 (RankCircuits.Cash.Proof.node q207 q202) q112 q202 q217 q216 (@RankCircuits.Cash.Proof.aj ℝ q16 q210 q202)
     let q219 := RankCircuits.Cash.Proof.node q110 q125
     have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q218 (@RankCircuits.Cash.Proof.aj ℝ q16 q219 q217)
     have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q68 rfl
     have q223 := RankCircuits.Cash.Proof.preL q18 _ _ _ 12 (@RankCircuits.Cash.Proof.epsL ℝ q16 q103)
     have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q223 rfl
     let q225 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72
     let q226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q18 12 q103)
     have q227 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q222 q224 (@RankCircuits.Cash.Proof.aj ℝ q16 q225 q226)
     have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
     have q229 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q103)
     have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q229 rfl
     let q231 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81
     let q232 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q109
     have q233 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q228 q230 (@RankCircuits.Cash.Proof.ajs ℝ q16 q231 q232)
     let q234 := RankCircuits.Cash.Proof.node q226 q231
     have q235 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q232 q225) q234
     have q236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q16 q225 q232) (@RankCircuits.Cash.Proof.aj ℝ q16 q226 q231) q235
     have q237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q227 q233 q236
     have q238 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q30 q153 q237
     have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q240 := @RankCircuits.Cash.Proof.left0 ℝ _ q110 q125 q232 RankCircuits.Cash.Proof.z q125 q239 (@RankCircuits.Cash.Proof.azl ℝ q16 q125)
     let q241 := RankCircuits.Cash.Proof.node q125 q225
     have q242 := @RankCircuits.Cash.Proof.right0 ℝ _ q232 q225 q219 q125 q241 q240 (@RankCircuits.Cash.Proof.aj ℝ q16 q125 q225)
     have q243 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q242 (@RankCircuits.Cash.Proof.aj ℝ q16 q241 q234)
     let q244 := RankCircuits.Cash.Proof.node q241 q234
     have q245 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q243 (@RankCircuits.Cash.Proof.aj ℝ q16 q244 q217)
     have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q248 := @RankCircuits.Cash.Proof.both ℝ _ q84 q73 q125 q225 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q124 q247 q179
     have q249 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q250 := @RankCircuits.Cash.Proof.left0 ℝ _ q82 q74 q231 RankCircuits.Cash.Proof.z q74 q249 (@RankCircuits.Cash.Proof.azl ℝ q16 q74)
     let q251 := RankCircuits.Cash.Proof.node q226 q74
     have q252 := @RankCircuits.Cash.Proof.right1 ℝ _ q226 q231 q96 q74 q251 q250 (@RankCircuits.Cash.Proof.aj ℝ q16 q226 q74)
     have q253 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q248 q252 (@RankCircuits.Cash.Proof.azl ℝ q16 q251)
     have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q255 := @RankCircuits.Cash.Proof.right0 ℝ _ q208 q201 q94 RankCircuits.Cash.Proof.z q201 q254 (@RankCircuits.Cash.Proof.azl ℝ q16 q201)
     have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q257 := @RankCircuits.Cash.Proof.both ℝ _ q94 q92 q210 q202 q201 RankCircuits.Cash.Proof.z q201 q255 q256 (@RankCircuits.Cash.Proof.azr ℝ q16 q201)
     have q258 := @RankCircuits.Cash.Proof.both ℝ _ q97 q98 q244 q217 q251 q201 (RankCircuits.Cash.Proof.node q251 q201) q253 q257 (@RankCircuits.Cash.Proof.aj ℝ q16 q251 q201)
     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q70 rfl
     have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
     have q262 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q260 q261 (@RankCircuits.Cash.Proof.ajs ℝ q16 q74 q226)
     have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q199 rfl
     have q264 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q262 q263 (@RankCircuits.Cash.Proof.aj ℝ q16 q251 q201)
     let q266 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33
     have q267 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.azr ℝ q16 q266)
     have q268 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q267 (@RankCircuits.Cash.Proof.aj ℝ q16 q149 q266)
     have q269 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.node q149 q266) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q106)
     have q270 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q268 q269
     have q274 := fun (q1 : ¬(q2 + q3) * q4 ≤ q6) => have q128 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q127 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q6 q1) :);
       have q143 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q102 q128 q142 :); have q176 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q153 q128 q175 :);
       have q185 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q143 q176 q184 :); have q186 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q101 rfl) q185 (@RankCircuits.Cash.Proof.mulR ℝ _ _ q112 q149 q166 q172 _ q160 q171 (@RankCircuits.Cash.Proof.aj ℝ q16 q166 q172)) :);
       have q221 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q186 q214 q220 :); have q246 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q221 q238 q245 :);
       have q259 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q100 q246 q258 :); have q265 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q15 rfl) q259 q264 :); have q271 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q265 q153 q270 :); have q272 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q271 q197
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q273 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q272 q67 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q43 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q149 q266 q54 q37 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q50 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) q179) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) q179) :);
       (RankCircuits.Cash.Proof.hfalse q273 :)
     exact Classical.byContradiction q274)
  unfold allowance capital target
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := State.pot s.base
   let q3 : ℝ := Nat.cast (Schedule.mass σ)
   let q4 : ℝ := Nat.cast P.s.G
   let q5 := q4 ^ 4
   let q6 := P.s.L
   let q7 := Book.Basket.bulk r.toBasket
   let q8 := q4 ^ 2
   let q9 := proceeds s r x
   let q10 : ℝ := Nat.cast σ.runs
   let q11 := q4 ^ 40
   let q12 := q4 ^ 3
   have q13 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q13
   have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ q6 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q6 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q6 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
   have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q4 _ 64 _ q18))
   have q21 := Grains.Proof.pre_pos _ 12 _ q20 Grains.Proof.eps_pos
   let q22 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q23 := @RankCircuits.Cash.Rules.castNatMul ℝ q22 σ.units (stride P)
   let q24 : ℝ := Nat.cast σ.units
   let q25 : ℝ := Nat.cast (stride P)
   have q26 := @RankCircuits.Cash.Proof.epsL ℝ q22 (RankCircuits.Cash.Proof.pre q25 1 RankCircuits.Cash.Proof.eps)
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q26) rfl
   have q28 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q24) (@RankCircuits.Cash.Proof.normAtom ℝ q22 q25) q27
   let q29 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
   have q30 := RankCircuits.Cash.Proof.preL q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q29)
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q30) (@Eq.refl Bool true)
   have q32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q23 q28) (@RankCircuits.Cash.Proof.normAtom ℝ q22 q7) q31
   have q33 := @RankCircuits.Cash.Proof.epsL ℝ q22 RankCircuits.Cash.Proof.eps
   let q34 : ℝ := Nat.cast (Scale.T P.s)
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q34 _ _ _ 1 1 q33) rfl
   have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q35
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q34 _ _ _ 2 1 q33) rfl
   have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q34) q37
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q34 _ _ _ 3 3 q33) rfl
   have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q39
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q34 _ _ _ 6 6 q33) rfl
   have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
   let q43 := RankCircuits.Cash.Proof.pre q34 12 RankCircuits.Cash.Proof.eps
   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q45 := q3 * q7
   have q46 := RankCircuits.Cash.Proof.normSub q45 _ _ _ _ q32 (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q44) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q47 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 (@Schedule.tank_ge P B r σ)
   have q48 := Grains.Proof.step _ _ _ q16 q17 27 28 _ 1 _ _ (Grains.Proof.nil q4) rfl
   let q49 := RankCircuits.Cash.Proof.pre q4 27 RankCircuits.Cash.Proof.eps
   let q50 := RankCircuits.Cash.Proof.pre q4 28 RankCircuits.Cash.Proof.eps
   have q51 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ q6 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q49 q50 q48 rfl
   have q52 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q49 q50 q51 rfl
   have q53 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 1024 q49 q50 q52 rfl
   let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   have q55 := Grains.Proof.repay 1000000 1024 13 q49 q50 (RankCircuits.Cash.Proof.node q54 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q49))
     (Grains.Proof.b_one 1000000 rfl) q53 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q56 := @RankCircuits.Cash.Proof.hpos ℝ q22 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q22 q50) rfl
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q22 q49) rfl
   let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q50
   let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@RankCircuits.Cash.Proof.aj ℝ q22 q59 q60)
   have q62 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q55 q56 q61
   have q63 := Grains.Proof.step _ _ _ q16 q17 26 28 _ 2 _ _ (Grains.Proof.nil q4) rfl
   let q64 := RankCircuits.Cash.Proof.pre q4 26 RankCircuits.Cash.Proof.eps
   have q65 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ q6 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 64 q64 q50 q63 rfl
   have q66 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2048 q64 q50 q65 rfl
   have q67 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 2048 q64 q50 q66 rfl
   have q68 := Grains.Proof.repay 1000000 2048 13 q64 q50 (RankCircuits.Cash.Proof.node q54 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q64))
     (Grains.Proof.b_one 1000000 rfl) q67 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q54)
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q22 q64) rfl
   let q70 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64
   have q71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q69 (@RankCircuits.Cash.Proof.aj ℝ q22 q59 q70)
   have q72 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q68 q56 q71
   have q73 := @RankCircuits.Cash.Proof.aLeaf ℝ q22 q50 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q50
   have q75 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q73 (@RankCircuits.Cash.Proof.aj ℝ q22 q74 q70)
   have q76 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q74 q70) q60
   have q77 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 q72 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q75 q76)
   have q78 := Grains.Proof.step _ _ _ q16 q17 0 28 _ 28 _ _ (Grains.Proof.nil q4) rfl
   have q79 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ q6 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 896 RankCircuits.Cash.Proof.eps q50 q78 rfl
   have q80 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 28672 RankCircuits.Cash.Proof.eps q50 q79 rfl
   have q81 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 28672 RankCircuits.Cash.Proof.eps q50 q80 rfl
   have q82 := Grains.Proof.repay 1000000 28672 13 RankCircuits.Cash.Proof.eps q50 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q54) (Grains.Proof.b_one 1000000 rfl) q81 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q54)
   have q83 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q59
   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) q33 rfl
   have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q57 q83
   have q86 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q82 q56 q85
   have q87 := @RankCircuits.Cash.Proof.aLeaf ℝ q22 q50 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q88 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q50
   have q89 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q88
   let q90 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q88
   have q91 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q87 q89) (@RankCircuits.Cash.Proof.aj ℝ q22 q90 q70)
   have q92 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q90 q70) q60
   have q93 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q77 q86 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q91 q92)
   have q94 := @RankCircuits.Cash.Proof.aLeaf ℝ q22 q50 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q50
   have q96 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q95
   let q97 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q95
   have q98 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q94 q96) (@RankCircuits.Cash.Proof.aj ℝ q22 q97 q70)
   have q99 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q97 q70) q60
   have q100 := Grains.Proof.pre_pos _ 28 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   have q101 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q100 rfl
   have q102 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q93 q101 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q98 q99)
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q22 q43) rfl
   have q104 := RankCircuits.Cash.Proof.preR q4 _ _ _ 28 (@RankCircuits.Cash.Proof.epsR ℝ q22 q43)
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q104 rfl
   let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   let q107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q4 28 q43)
   have q108 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q103 q105 (@RankCircuits.Cash.Proof.aj ℝ q22 q106 q107)
   have q109 := RankCircuits.Cash.Proof.preR q4 _ _ _ 26 (@RankCircuits.Cash.Proof.epsR ℝ q22 q43)
   have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   let q111 := RankCircuits.Cash.Proof.node q106 q107
   let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 26 q43)
   have q113 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q108 q110 (@RankCircuits.Cash.Proof.aj ℝ q22 q111 q112)
   have q114 := RankCircuits.Cash.Proof.preR q4 _ _ _ 27 (@RankCircuits.Cash.Proof.epsR ℝ q22 q43)
   have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q114 rfl
   let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 27 q43)
   have q117 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q111 q112) q116
   have q118 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q113 q115 q117
   let q119 := RankCircuits.Cash.Proof.pre q25 1 q29
   let q120 := RankCircuits.Cash.Proof.pre q24 1 q119
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q22 q120) (@Eq.refl Bool true)
   have q122 := RankCircuits.Cash.Proof.preR q4 _ _ _ 28 (@RankCircuits.Cash.Proof.epsR ℝ q22 q120)
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q122 rfl
   let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q120
   let q125 := RankCircuits.Cash.Proof.pre q4 28 q120
   let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q125
   have q127 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q121 q123 (@RankCircuits.Cash.Proof.ajs ℝ q22 q124 q126)
   have q128 := RankCircuits.Cash.Proof.preR q4 _ _ _ 26 (@RankCircuits.Cash.Proof.epsR ℝ q22 q120)
   have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q128 rfl
   let q130 := RankCircuits.Cash.Proof.node q126 q124
   let q131 := RankCircuits.Cash.Proof.pre q4 26 q120
   let q132 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q131
   have q133 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q127 q129 (@RankCircuits.Cash.Proof.aj ℝ q22 q130 q132)
   have q134 := RankCircuits.Cash.Proof.preR q4 _ _ _ 27 (@RankCircuits.Cash.Proof.epsR ℝ q22 q120)
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q134 rfl
   let q136 := RankCircuits.Cash.Proof.pre q4 27 q120
   let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q136
   have q138 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.node q130 q132) q137
   have q139 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q133 q135 q138
   let q140 := RankCircuits.Cash.Proof.node q137 q112
   have q141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q22 q112 q137) (@RankCircuits.Cash.Proof.aj ℝ q22 q111 q140)
   let q142 := RankCircuits.Cash.Proof.node q116 q124
   have q143 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q22 q116 q124) (@RankCircuits.Cash.Proof.aj ℝ q22 q126 q142)
   let q144 := RankCircuits.Cash.Proof.node q126 q142
   have q145 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q143 (@RankCircuits.Cash.Proof.aj ℝ q22 q144 q132)
   have q146 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q111 q140) (RankCircuits.Cash.Proof.node q144 q132)
   have q147 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q145 q146
   have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q139 q147
   have q149 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q102 q148
   have q150 := Grains.Proof.pre_pos _ 10 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   have q151 := Grains.Proof.pre_pos _ 9 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   have q152 := @RankCircuits.Cash.Proof.normAtom ℝ q22 (burden r)
   let q153 := RankCircuits.Cash.Proof.pre (burden r) 1 RankCircuits.Cash.Proof.eps
   have q154 := RankCircuits.Cash.Proof.preL q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q153)
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q154) (@Eq.refl Bool true)
   have q156 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q23 q28) q152 q155
   have q157 := RankCircuits.Cash.Proof.normAdd _ (q3 * burden r) _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q2) q156 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q158 := @RankCircuits.Cash.Rules.div_rule ℝ q22 (Schedule.tank σ) q5
   let q159 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q160 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q159)
   have q161 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (RankCircuits.Cash.Proof.preL q25 _ _ _ 1 q160)
   have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 rfl
   have q163 := RankCircuits.Cash.Proof.normMul q45 _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q162
   have q164 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q157 (Eq.trans q158 q163) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q165 := @RankCircuits.Cash.Proof.normAtom ℝ q22 (resets s r)
   let q166 := RankCircuits.Cash.Proof.pre (resets s r) 1 RankCircuits.Cash.Proof.eps
   have q167 := RankCircuits.Cash.Proof.preL q6 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q166)
   have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
   have q169 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q6) q165 q168
   have q170 := RankCircuits.Cash.Proof.preL q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q166)
   have q171 := RankCircuits.Cash.Proof.preR q6 _ _ _ 1 (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q170)
   have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 (@Eq.refl Bool true)
   have q173 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q28 q169 q172
   have q174 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q164 q173 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q175 := RankCircuits.Cash.Proof.pre q8⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q176 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q175)
   have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 (@Eq.refl Bool true)
   have q178 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q8⁻¹)) q177
   have q179 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q22 q7 q8) q178
   have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q33 rfl
   have q181 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q22 2) q180
   let q182 := RankCircuits.Cash.Proof.pre q7 1 q175
   have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q22 q182) (@Eq.refl Bool true)
   have q184 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q179 q181 q183
   have q185 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q184
   have q186 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q152 q185 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q187 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q186 q169 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q188 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
   have q189 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q188 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q190 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q9) q189
   let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 1 q166)
   let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q188
   have q193 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q182) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153)) (RankCircuits.Cash.Proof.node q192 q191)
   have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q22 q191 q192) q193
   have q195 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q187 q190 q194
   have q196 := @RankCircuits.Cash.Proof.preL ℝ _ q25 RankCircuits.Cash.Proof.eps q182 q182 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q182)
   let q197 := RankCircuits.Cash.Proof.pre q25 1 q182
   have q198 := @RankCircuits.Cash.Proof.preL ℝ _ q24 (RankCircuits.Cash.Proof.pre q25 1 RankCircuits.Cash.Proof.eps) q182 q197 1 q196
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q198 (@Eq.refl Bool true)
   have q200 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q199 q155 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q201 := RankCircuits.Cash.Proof.preL q25 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q188)
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q201) (@Eq.refl Bool true)
   have q203 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q202 q172 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q204 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q200 q203 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q205 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q28 q195 q204
   have q206 := @RankCircuits.Cash.Proof.azl ℝ q22 RankCircuits.Cash.Proof.z
   let q207 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q25 1 q188)
   have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q209 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 (RankCircuits.Cash.Proof.pre q6 1 (RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q25 1 q166))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q208 q209 q206
   have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 (RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q25 1 q153)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q212 := RankCircuits.Cash.Proof.pre q24 1 q197
   have q213 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q212 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q211 q213 q206
   have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q210 q214 q206
   let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207
   have q217 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q209 (@RankCircuits.Cash.Proof.azr ℝ q22 q216)
   let q218 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q218
   have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q217 (@RankCircuits.Cash.Proof.aj ℝ q22 q219 q216)
   let q221 := RankCircuits.Cash.Proof.pre q7 1 q159
   let q222 := RankCircuits.Cash.Proof.pre q25 1 q221
   let q223 := RankCircuits.Cash.Proof.pre q24 1 q222
   let q224 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q223
   let q225 := RankCircuits.Cash.Proof.node q219 q216
   have q226 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q220 (@RankCircuits.Cash.Proof.aj ℝ q22 q224 q225)
   let q227 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q212
   have q228 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q211 (@RankCircuits.Cash.Proof.azl ℝ q22 q227)
   have q229 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q224 q225) q227
   have q230 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 q228 q229
   have q231 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q174 (RankCircuits.Cash.Proof.normNeg _ _ _ q205 q215) q230
   have q232 := @RankCircuits.Cash.Rules.div_rule ℝ q22 (Schedule.tank σ) q11
   let q233 := RankCircuits.Cash.Proof.pre q11⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q234 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q233)
   have q235 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (RankCircuits.Cash.Proof.preL q25 _ _ _ 1 q234)
   have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q235 rfl
   have q237 := RankCircuits.Cash.Proof.normMul q45 _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q236
   have q238 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q233)
   let q239 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
   let q240 := RankCircuits.Cash.Proof.pre q10 1 q233
   have q241 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q239 q233 q240 1 q238
   have q242 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (RankCircuits.Cash.Proof.preR q25 _ _ _ 1 q241)
   have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl
   let q244 := RankCircuits.Cash.Proof.pre q7 1 q233
   let q245 := RankCircuits.Cash.Proof.pre q25 1 q244
   have q246 := RankCircuits.Cash.Proof.preB q24 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q245)
   have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q246 (@Eq.refl Bool true)
   let q248 := RankCircuits.Cash.Proof.pre q7 1 q240
   let q249 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q25 1 q248)
   let q250 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q249
   let q251 := RankCircuits.Cash.Proof.pre q24 2 q245
   let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
   have q253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q247 (@RankCircuits.Cash.Proof.ajs ℝ q22 q250 q252)
   have q254 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q24 q10 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q24) (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
     (Eq.trans q232 q237) q253
   let q255 := RankCircuits.Cash.Proof.node q219 q252
   have q256 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q22 q219 q252) (@RankCircuits.Cash.Proof.aj ℝ q22 q255 q216)
   let q257 := RankCircuits.Cash.Proof.node q255 q216
   have q258 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.aj ℝ q22 q224 q257)
   have q259 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q224 q257) (RankCircuits.Cash.Proof.node q250 q227)
   have q260 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q258 (@RankCircuits.Cash.Proof.ajs ℝ q22 q227 q250) q259
   have q261 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q231 q254 q260
   have q262 := @RankCircuits.Cash.Rules.div_rule ℝ q22 (Schedule.tank σ) q12
   let q263 := RankCircuits.Cash.Proof.pre q12⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q264 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q263)
   have q265 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (RankCircuits.Cash.Proof.preL q25 _ _ _ 1 q264)
   have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 rfl
   have q267 := RankCircuits.Cash.Proof.normMul q45 _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q266
   let q268 := RankCircuits.Cash.Proof.pre q7 1 q263
   let q269 := RankCircuits.Cash.Proof.pre q25 1 q268
   let q270 := RankCircuits.Cash.Proof.pre q24 1 q269
   have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q270 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q272 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q262 q267) q271
   have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q201) rfl
   have q274 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q23 q28) (@RankCircuits.Cash.Proof.normAtom ℝ q22 q9) q273
   have q275 := RankCircuits.Cash.Proof.normAdd _ (q3 * q9) _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q2) q274 (@RankCircuits.Cash.Proof.aj ℝ q22 q219 q216)
   have q276 := @RankCircuits.Cash.Proof.aj ℝ q22 q225 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q270)
   have q277 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q275 q272 q276
   have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q280 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q281 := @RankCircuits.Cash.Proof.both ℝ _ q219 q216 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q218) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q207) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q279 q280 q206
   have q282 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q278 q206
   have q283 := @RankCircuits.Cash.Proof.left0 ℝ _ q219 q252 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q218) RankCircuits.Cash.Proof.z q252 q279 (@RankCircuits.Cash.Proof.azl ℝ q22 q252)
   have q284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q283 q280 (@RankCircuits.Cash.Proof.azr ℝ q22 q252)
   have q285 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.aj ℝ q22 q224 q252)
   let q286 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q270
   let q287 := RankCircuits.Cash.Proof.node q286 q250
   have q288 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q22 q250 q286) (@RankCircuits.Cash.Proof.aj ℝ q22 q287 q227)
   have q289 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q224 q252) (RankCircuits.Cash.Proof.node q287 q227)
   have q290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q285 q288 q289
   have q291 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q261 (RankCircuits.Cash.Proof.normNeg _ _ _ q277 q282) q290
   have q293 := Grains.Proof.pre_pos _ 40 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   have q294 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q223 RankCircuits.Cash.Proof.eps q223 40 (@RankCircuits.Cash.Proof.epsR ℝ q22 q223)
   have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q294 (@Eq.refl Bool true)
   have q296 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q251 RankCircuits.Cash.Proof.eps q251 40 (@RankCircuits.Cash.Proof.epsR ℝ q22 q251)
   have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q296 (@Eq.refl Bool true)
   let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 40 q223)
   let q299 := RankCircuits.Cash.Proof.pre q4 40 q251
   let q300 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q299
   have q301 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q295 q297 (@RankCircuits.Cash.Proof.aj ℝ q22 q298 q300)
   have q302 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q270 RankCircuits.Cash.Proof.eps q270 40 (@RankCircuits.Cash.Proof.epsR ℝ q22 q270)
   have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q302 (@Eq.refl Bool true)
   have q304 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q249 RankCircuits.Cash.Proof.eps q249 40 (@RankCircuits.Cash.Proof.epsR ℝ q22 q249)
   have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q304 (@Eq.refl Bool true)
   let q306 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 40 q270)
   let q307 := RankCircuits.Cash.Proof.pre q4 40 q249
   let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
   have q309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q303 q305 (@RankCircuits.Cash.Proof.aj ℝ q22 q306 q308)
   have q310 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q212 RankCircuits.Cash.Proof.eps q212 40 (@RankCircuits.Cash.Proof.epsR ℝ q22 q212)
   have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q310 (@Eq.refl Bool true)
   let q312 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q4 40 q212)
   have q313 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q306 q308) q312
   have q314 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q309 q311 q313
   have q315 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q301 q314 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q33) rfl
   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q33) rfl
   have q319 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q318
   have q320 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q319 q317
   have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 1 q33) rfl
   have q322 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q320 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q4) q321
   have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 5 5 q33) rfl
   have q324 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q322 q323
   have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 10 10 q33) rfl
   have q326 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q324 q325
   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 20 20 q33) rfl
   have q328 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q326 q327
   have q329 := RankCircuits.Cash.Proof.preL q4 _ _ _ 40 (@RankCircuits.Cash.Proof.epsL ℝ q22 q233)
   have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q329 rfl
   have q331 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 40 q233)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q332 := Grains.Proof.invert _ _ _ _ _ q328 (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q11⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q293 rfl) q330 q331
   have q333 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q233 RankCircuits.Cash.Proof.eps q233 1 (@RankCircuits.Cash.Proof.epsR ℝ q22 q233)
   have q334 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q233 q29 q244 1 q333
   have q335 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q233 q119 q245 2 q334
   have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 40 q335) rfl
   let q337 := RankCircuits.Cash.Proof.pre q24 2 q119
   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q337) (@Eq.refl Bool true)
   let q339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q337
   let q340 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q299
   have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q338 q336 (@RankCircuits.Cash.Proof.ajs ℝ q22 q339 q340)
   have q342 := RankCircuits.Cash.Proof.preR q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q22 q233)
   have q343 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q233 q239 q240 1 q342
   let q344 := RankCircuits.Cash.Proof.pre q7 1 q239
   have q345 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q233 q344 q248 1 q343
   have q346 := RankCircuits.Cash.Proof.preL q4 _ _ _ 40 (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q345)
   have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q346 rfl
   let q348 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q25 1 q344)
   have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q348) (@Eq.refl Bool true)
   let q350 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q348
   have q351 := @RankCircuits.Cash.Proof.aj ℝ q22 q350 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307)
   have q352 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q349 q347 q351
   have q353 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q341 q352 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q299 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q355 := @RankCircuits.Cash.Proof.right0 ℝ _ q340 q339 q300 RankCircuits.Cash.Proof.z q339 q354 (@RankCircuits.Cash.Proof.azl ℝ q22 q339)
   let q356 := RankCircuits.Cash.Proof.node q298 q339
   have q357 := @RankCircuits.Cash.Proof.left1 ℝ _ q298 q300 (RankCircuits.Cash.Proof.node q340 q339) q339 q356 q355 (@RankCircuits.Cash.Proof.aj ℝ q22 q298 q339)
   have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q307 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q359 := RankCircuits.Cash.Proof.node q306 q350
   have q360 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q22 q306 q350) q358 (@RankCircuits.Cash.Proof.azr ℝ q22 q359)
   have q361 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q360 (@RankCircuits.Cash.Proof.aj ℝ q22 q359 q312)
   have q362 := @RankCircuits.Cash.Proof.aj ℝ q22 q356 (RankCircuits.Cash.Proof.node q359 q312)
   have q363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q361 q362
   have q365 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   have q366 := RankCircuits.Cash.Proof.preB q4 _ _ _ 40 2 (@RankCircuits.Cash.Proof.epsR ℝ q22 q223)
   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q366 rfl
   have q368 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q337 RankCircuits.Cash.Proof.eps q337 2 (@RankCircuits.Cash.Proof.epsR ℝ q22 q337)
   have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q368 (@Eq.refl Bool true)
   let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 42 q223)
   let q371 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 q337)
   have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q369 (@RankCircuits.Cash.Proof.ajs ℝ q22 q370 q371)
   have q373 := RankCircuits.Cash.Proof.preB q4 _ _ _ 40 2 (@RankCircuits.Cash.Proof.epsR ℝ q22 q270)
   have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q373 rfl
   have q375 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q348 RankCircuits.Cash.Proof.eps q348 2 (@RankCircuits.Cash.Proof.epsR ℝ q22 q348)
   have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q375 (@Eq.refl Bool true)
   let q377 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 42 q270)
   let q378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 q348)
   have q379 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q374 q376 (@RankCircuits.Cash.Proof.ajs ℝ q22 q377 q378)
   have q380 := RankCircuits.Cash.Proof.preB q4 _ _ _ 40 2 (@RankCircuits.Cash.Proof.epsR ℝ q22 q212)
   have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q380 rfl
   let q382 := RankCircuits.Cash.Proof.node q378 q377
   let q383 := RankCircuits.Cash.Proof.pre q4 42 q212
   let q384 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q383
   have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q381 (@RankCircuits.Cash.Proof.ajs ℝ q22 q382 q384)
   have q386 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q372 q385 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q388 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q175 RankCircuits.Cash.Proof.eps q175 1 (@RankCircuits.Cash.Proof.epsR ℝ q22 q175)
   have q389 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q175 q29 q182 1 q388
   have q390 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q175 q119 q197 1 q389
   have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 40 q390) rfl
   let q392 := RankCircuits.Cash.Proof.pre q4 40 q120
   have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q392) (@Eq.refl Bool true)
   let q394 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q392
   let q395 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q383
   have q396 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q393 q391 (@RankCircuits.Cash.Proof.ajs ℝ q22 q394 q395)
   have q397 := RankCircuits.Cash.Proof.preL q4 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q22 q175)
   have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 rfl
   have q399 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 q175)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q400 := Grains.Proof.invert _ _ _ _ _ q319 (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q8⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q365 rfl) q398 q399
   have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q383 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q402 := @RankCircuits.Cash.Proof.right0 ℝ _ q395 q394 q384 RankCircuits.Cash.Proof.z q394 q401 (@RankCircuits.Cash.Proof.azl ℝ q22 q394)
   let q403 := RankCircuits.Cash.Proof.node q394 q382
   have q404 := @RankCircuits.Cash.Proof.left0 ℝ _ q384 q382 (RankCircuits.Cash.Proof.node q395 q394) q394 q403 q402 (@RankCircuits.Cash.Proof.aj ℝ q22 q394 q382)
   have q405 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q371 q370) q403
   have q406 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q404 q405
   have q408 := Grains.Proof.pre_pos _ 4 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   have q409 := RankCircuits.Cash.Proof.preB q4 _ _ _ 40 4 (@RankCircuits.Cash.Proof.epsR ℝ q22 q120)
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q409 rfl
   have q411 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2 4 (@RankCircuits.Cash.Proof.epsR ℝ q22 q348)
   have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q411 rfl
   have q413 := RankCircuits.Cash.Proof.preB q4 _ _ _ 42 4 (@RankCircuits.Cash.Proof.epsR ℝ q22 q270)
   have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q413 rfl
   let q415 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 6 q348)
   let q416 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 46 q270)
   have q417 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q412 q414 (@RankCircuits.Cash.Proof.ajs ℝ q22 q415 q416)
   let q418 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q4 44 q120)
   let q419 := RankCircuits.Cash.Proof.node q416 q415
   have q420 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q410 q417 (@RankCircuits.Cash.Proof.aj ℝ q22 q418 q419)
   have q421 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2 4 (@RankCircuits.Cash.Proof.epsR ℝ q22 q337)
   have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q421 rfl
   have q423 := RankCircuits.Cash.Proof.preB q4 _ _ _ 42 4 (@RankCircuits.Cash.Proof.epsR ℝ q22 q223)
   have q424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q423 rfl
   let q425 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 6 q337)
   let q426 := RankCircuits.Cash.Proof.pre q4 46 q223
   let q427 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q426
   have q428 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q422 q424 (@RankCircuits.Cash.Proof.aj ℝ q22 q425 q427)
   have q429 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q425 q427) (RankCircuits.Cash.Proof.node q418 q419)
   have q430 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q428 q420 q429
   have q432 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q159 RankCircuits.Cash.Proof.eps q159 1 (@RankCircuits.Cash.Proof.epsR ℝ q22 q159)
   have q433 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q159 q29 q221 1 q432
   have q434 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q159 q119 q222 1 q433
   have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 42 q434) rfl
   let q436 := RankCircuits.Cash.Proof.pre q4 42 q120
   have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q436) (@Eq.refl Bool true)
   let q438 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q436
   let q439 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q426
   have q440 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q437 q435 (@RankCircuits.Cash.Proof.ajs ℝ q22 q438 q439)
   have q441 := RankCircuits.Cash.Proof.preL q4 _ _ _ 4 (@RankCircuits.Cash.Proof.epsL ℝ q22 q159)
   have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q441 rfl
   have q443 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 q159)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q444 := Grains.Proof.invert _ _ _ _ _ q320 (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q408 rfl) q442 q443
   have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q426 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q446 := @RankCircuits.Cash.Proof.left1 ℝ _ q425 q427 q439 RankCircuits.Cash.Proof.z q425 q445 (@RankCircuits.Cash.Proof.azr ℝ q22 q425)
   let q447 := RankCircuits.Cash.Proof.node q416 q438
   have q448 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q22 q416 q438) (@RankCircuits.Cash.Proof.aj ℝ q22 q447 q415)
   let q449 := RankCircuits.Cash.Proof.node q447 q415
   have q450 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q448 (@RankCircuits.Cash.Proof.aj ℝ q22 q418 q449)
   have q451 := @RankCircuits.Cash.Proof.aj ℝ q22 q425 (RankCircuits.Cash.Proof.node q418 q449)
   have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q446 q450 q451
   have q454 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q16 q17) Grains.Proof.eps_pos
   have q455 := RankCircuits.Cash.Proof.preB q4 _ _ _ 46 3 (@RankCircuits.Cash.Proof.epsR ℝ q22 q270)
   have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q455 rfl
   have q457 := RankCircuits.Cash.Proof.preB q4 _ _ _ 42 3 (@RankCircuits.Cash.Proof.epsR ℝ q22 q120)
   have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q457 rfl
   let q459 := RankCircuits.Cash.Proof.pre q4 49 q270
   let q460 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q459
   let q461 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 45 q120)
   have q462 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q456 q458 (@RankCircuits.Cash.Proof.ajs ℝ q22 q460 q461)
   have q463 := RankCircuits.Cash.Proof.preB q4 _ _ _ 6 3 (@RankCircuits.Cash.Proof.epsR ℝ q22 q348)
   have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q463 rfl
   let q465 := RankCircuits.Cash.Proof.node q461 q460
   let q466 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 q348)
   have q467 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q462 q464 (@RankCircuits.Cash.Proof.ajs ℝ q22 q465 q466)
   have q468 := RankCircuits.Cash.Proof.preB q4 _ _ _ 44 3 (@RankCircuits.Cash.Proof.epsR ℝ q22 q120)
   have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q468 rfl
   let q470 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q4 47 q120)
   let q471 := RankCircuits.Cash.Proof.node q466 q465
   have q472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q469 q467 (@RankCircuits.Cash.Proof.ajs ℝ q22 q470 q471)
   have q473 := RankCircuits.Cash.Proof.preB q4 _ _ _ 6 3 (@RankCircuits.Cash.Proof.epsR ℝ q22 q337)
   have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q473 rfl
   let q475 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 q337)
   have q476 := @RankCircuits.Cash.Proof.ajs ℝ q22 q475 (RankCircuits.Cash.Proof.node q471 q470)
   have q477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q474 q472 q476
   have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q33) rfl
   have q480 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q319 (@RankCircuits.Cash.Proof.normAtom ℝ q22 q4) q479
   have q481 := RankCircuits.Cash.Proof.preL q4 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q22 q263)
   have q482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q481 rfl
   have q483 := @RankCircuits.Cash.Proof.ajs ℝ q22 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 3 q263)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q484 := Grains.Proof.invert _ _ _ _ _ q480 (@RankCircuits.Cash.Proof.normAtom ℝ q22 (q12⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q454 rfl) q482 q483
   have q485 := @RankCircuits.Cash.Proof.preR ℝ _ q7 q263 RankCircuits.Cash.Proof.eps q263 1 (@RankCircuits.Cash.Proof.epsR ℝ q22 q263)
   have q486 := @RankCircuits.Cash.Proof.preR ℝ _ q25 q263 q29 q268 1 q485
   have q487 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q263 q119 q269 1 q486
   have q488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 46 q487) rfl
   let q489 := RankCircuits.Cash.Proof.pre q4 46 q120
   have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q22 q489) (@Eq.refl Bool true)
   let q491 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q489
   let q492 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q459
   have q493 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q490 q488 (@RankCircuits.Cash.Proof.ajs ℝ q22 q491 q492)
   have q494 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q459 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q495 := @RankCircuits.Cash.Proof.left1 ℝ _ q461 q460 q492 RankCircuits.Cash.Proof.z q461 q494 (@RankCircuits.Cash.Proof.azr ℝ q22 q461)
   let q496 := RankCircuits.Cash.Proof.node q466 q461
   have q497 := @RankCircuits.Cash.Proof.left1 ℝ _ q466 q465 q492 q461 q496 q495 (@RankCircuits.Cash.Proof.aj ℝ q22 q466 q461)
   have q498 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q497 (@RankCircuits.Cash.Proof.aj ℝ q22 q496 q470)
   have q499 := @RankCircuits.Cash.Proof.aj ℝ q22 (RankCircuits.Cash.Proof.node q496 q470) (RankCircuits.Cash.Proof.node q475 q491)
   have q500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q498 (@RankCircuits.Cash.Proof.aj ℝ q22 q475 q491) q499
   have q502 := @RankCircuits.Cash.Proof.preB ℝ _ q4 RankCircuits.Cash.Proof.eps q120 q120 9 37 (@RankCircuits.Cash.Proof.epsL ℝ q22 q120)
   have q503 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q502 (@Eq.refl Bool true)
   have q504 := RankCircuits.Cash.Proof.preL q4 _ _ _ 9 (@RankCircuits.Cash.Proof.epsL ℝ q22 q337)
   have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q504 rfl
   have q506 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q503 q505 (@RankCircuits.Cash.Proof.ajs ℝ q22 q491 q475)
   have q507 := RankCircuits.Cash.Proof.preB q4 _ _ _ 9 36 (@RankCircuits.Cash.Proof.epsL ℝ q22 q120)
   have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q507 rfl
   have q509 := RankCircuits.Cash.Proof.preL q4 _ _ _ 9 (@RankCircuits.Cash.Proof.epsL ℝ q22 q348)
   have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q509 rfl
   have q511 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q508 q510 (@RankCircuits.Cash.Proof.ajs ℝ q22 q461 q466)
   have q512 := RankCircuits.Cash.Proof.preB q4 _ _ _ 9 38 (@RankCircuits.Cash.Proof.epsL ℝ q22 q120)
   have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q512 rfl
   have q514 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q511 q513 (@RankCircuits.Cash.Proof.aj ℝ q22 q496 q470)
   have q515 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q506 q514 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q517 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q22 q239)
   have q518 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q239 q119 (RankCircuits.Cash.Proof.pre q25 1 q344) 1 (RankCircuits.Cash.Proof.preR q25 _ _ _ 1 q517)
   have q519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q518 rfl
   have q520 := @RankCircuits.Cash.Proof.preB ℝ _ q24 RankCircuits.Cash.Proof.eps q119 q119 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q22 q119)
   have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q520 (@Eq.refl Bool true)
   let q522 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q120
   have q523 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q239) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 RankCircuits.Cash.Proof.eps)) q522 q350 q339
     (RankCircuits.Cash.Proof.node q339 q350) q519 q521 (@RankCircuits.Cash.Proof.ajs ℝ q22 q350 q339)
   have q524 := RankCircuits.Cash.Proof.normMul _ q45 _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q24 q10 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q22 q24) (@RankCircuits.Cash.Proof.normAtom ℝ _ q10)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q32 q523
   have q525 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q337 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q526 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q348 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q527 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q337
   let q528 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q348
   have q529 := @RankCircuits.Cash.Proof.both ℝ _ q339 q350 q527 q528 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q525 q526 q206
   have q530 := RankCircuits.Cash.Proof.preL q4 _ _ _ 10 (@RankCircuits.Cash.Proof.epsL ℝ q22 q120)
   have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q530 rfl
   have q532 := RankCircuits.Cash.Proof.normMul _ q45 _ _ _ q324 q32 q531
   let q533 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 10 q120)
   have q534 := @RankCircuits.Cash.Proof.aj ℝ q22 q527 (RankCircuits.Cash.Proof.node q528 q533)
   have q535 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q22 q533 q528) q534
   have q536 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q532 (RankCircuits.Cash.Proof.normNeg _ _ _ q524 q529) q535
   have q537 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q536 h
   let q538 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 37 q120)
   have q539 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q525 (@RankCircuits.Cash.Proof.azr ℝ q22 q538)
   let q540 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 36 q120)
   have q541 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q526 (@RankCircuits.Cash.Proof.azr ℝ q22 q540)
   let q542 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre q4 38 q120)
   let q543 := RankCircuits.Cash.Proof.node q533 q542
   have q544 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q541 (@RankCircuits.Cash.Proof.ajs ℝ q22 q542 q533) (@RankCircuits.Cash.Proof.aj ℝ q22 q540 q543)
   have q545 := @RankCircuits.Cash.Proof.aj ℝ q22 q538 (RankCircuits.Cash.Proof.node q540 q543)
   have q546 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q539 q544 q545
   have q548 := RankCircuits.Cash.Proof.preB q4 _ _ _ 10 28 (@RankCircuits.Cash.Proof.epsL ℝ q22 q120)
   have q549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q548 rfl
   have q550 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q549 q531 (@RankCircuits.Cash.Proof.ajs ℝ q22 q542 q533)
   have q551 := RankCircuits.Cash.Proof.preB q4 _ _ _ 10 26 (@RankCircuits.Cash.Proof.epsL ℝ q22 q120)
   have q552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q551 rfl
   have q553 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q550 q552 (@RankCircuits.Cash.Proof.ajs ℝ q22 q543 q540)
   have q554 := RankCircuits.Cash.Proof.preB q4 _ _ _ 10 27 (@RankCircuits.Cash.Proof.epsL ℝ q22 q120)
   have q555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q554 rfl
   have q556 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q555 q553 q545
   have q558 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q559 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q125 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q560 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q561 := @RankCircuits.Cash.Proof.left1 ℝ _ q116 q124 q522 RankCircuits.Cash.Proof.z q116 q560 (@RankCircuits.Cash.Proof.azr ℝ q22 q116)
   have q562 := @RankCircuits.Cash.Proof.both ℝ _ q126 q142 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q125) q522 RankCircuits.Cash.Proof.z q116 q116 q559 q561 (@RankCircuits.Cash.Proof.azl ℝ q22 q116)
   have q563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q562 q558 (@RankCircuits.Cash.Proof.azr ℝ q22 q116)
   have q564 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q565 := @RankCircuits.Cash.Proof.left0 ℝ _ q137 q112 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136) RankCircuits.Cash.Proof.z q112 q564 (@RankCircuits.Cash.Proof.azl ℝ q22 q112)
   have q566 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q565 (@RankCircuits.Cash.Proof.aj ℝ q22 q111 q112)
   have q567 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q566 q563 q117
   have q569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q22 q43) rfl
   have q570 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q104 rfl
   have q571 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q569 q570 (@RankCircuits.Cash.Proof.aj ℝ q22 q106 q107)
   have q572 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   have q573 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q571 q572 (@RankCircuits.Cash.Proof.aj ℝ q22 q111 q112)
   have q574 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
   have q575 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q573 q574 q117
   have q577 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q578 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q579 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q580 := @RankCircuits.Cash.Proof.cLeaf ℝ q22 q50 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q581 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q579 q580 q206
   have q582 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q581 q578 q206
   have q583 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q582 q577 q206
   have q585 := fun (q1 : ¬q2 + q3 * burden r + Schedule.tank σ / q5 + Nat.cast σ.units * Nat.cast (stride P) * (q6 * resets s r) - Nat.cast σ.units * Nat.cast
     (stride P) * (burden r + q7 / q8 / 2 + q6 * resets s r - q9) + (Nat.cast σ.units + q10) * (Schedule.tank σ / q11) ≤ q2 + q3 * q9 - Schedule.tank σ / q12) =>
     have q292 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q291 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q316 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q292 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q293 rfl) q315 :); have q364 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q316 (RankCircuits.Cash.Proof.heqMul _ _ _ q332 q353) q363 :);
     have q387 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q364 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q365 rfl) q386 :); have q407 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q387
     (RankCircuits.Cash.Proof.heqMul _ _ _ q400 q396) q406 :); have q431 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q407 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q408 rfl) q430 :);
     have q453 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q431 (RankCircuits.Cash.Proof.heqMul _ _ _ q444 q440) q452 :); have q478 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q453
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q454 rfl) q477 :); have q501 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q478 (RankCircuits.Cash.Proof.heqMul _ _ _ q484 q493) q500 :);
     have q516 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q151 rfl) q501 q515 :); have q547 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q516 q537 q546 :);
     have q557 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q150 rfl) q547 q556 :); have q568 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q149 q557 q567 :);
     have q576 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q568 q575 :); have q584 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q576 q102 q583 :);
     (RankCircuits.Cash.Proof.hfalse q584 :)
   exact Classical.byContradiction q585)

variable {s σ} {i j k : ℕ} {c : P.Cargo}

theorem Checkpoint.close_enough (h : s.Checkpoint σ i j k x c)
    (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) :
    s.base.Below ((P.s.T : ℝ)^100) x :=
  h.close.mono (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 : ℝ := Nat.cast (Scale.T P.s)
                    have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                    have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                    have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                    have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                    have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                    have q11 := Grains.Proof.pre_pos _ 45 _ q10 Grains.Proof.eps_pos
                    let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q13 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                    have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q13) rfl
                    have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q14
                    have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q13) rfl
                    have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q13) rfl
                    have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q18
                    have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q13) rfl
                    have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                    have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 1 q13) rfl
                    have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q22
                    have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 11 11 q13) rfl
                    have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                    have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 22 22 q13) rfl
                    have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                    have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 44 1 q13) rfl
                    have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q28
                    let q30 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps
                    have q31 := RankCircuits.Cash.Proof.preR q2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsR ℝ q12 q30)
                    have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                    let q33 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps
                    have q34 := RankCircuits.Cash.Proof.preR q2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsR ℝ q12 q33)
                    have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                    let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 45 q30)
                    let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 45 q33)
                    have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q35 (@RankCircuits.Cash.Proof.aj ℝ q12 q36 q37)
                    have q39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q29 q38
                    have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q13) rfl
                    have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 2 _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                      (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 1 q13) rfl)) q40
                    have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q13) rfl
                    have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                    have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q13) rfl
                    have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q43 q44
                    have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q13) rfl
                    have q47 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q46
                    have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q13) rfl
                    have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q48
                    have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q13) rfl
                    have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q50
                    have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q39 (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q52) (@RankCircuits.Cash.Proof.left0 ℝ _ q36 q37 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q36 _)
                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q37))
                    have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 45 55 q13) rfl
                    have q56 := RankCircuits.Cash.Proof.preL q2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsL ℝ q12 q30)
                    have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                    let q58 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps)
                    have q59 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q57 q55 (@RankCircuits.Cash.Proof.ajs ℝ q12 q36 q58)
                    have q60 := RankCircuits.Cash.Proof.preL q2 _ _ _ 45 (@RankCircuits.Cash.Proof.epsL ℝ q12 q33)
                    have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                    have q62 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q58 q36) q37
                    have q63 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q59 q61 q62
                    have q65 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge i σ.units hi
                    have q66 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Nat.cast σ.units)
                    have q67 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Nat.cast i)
                    have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q66 (RankCircuits.Cash.Proof.normNeg _ _ _ q67 q68) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q71 := @RankCircuits.Cash.Rules.castNatPow ℝ q12 P.s.G 9
                    let q72 : ℝ := Nat.cast P.s.G
                    have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q72 _ _ _ 2 2 q13) rfl
                    have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                      (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q13) rfl)) q73
                    have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q72 _ _ _ 4 4 q13) rfl
                    have q76 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q75
                    have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q72 _ _ _ 8 1 q13) rfl
                    have q78 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q76 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q72) q77
                    have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre (Nat.cast σ.units) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q80 := RankCircuits.Cash.Proof.pre q72 9 RankCircuits.Cash.Proof.eps
                    have q81 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast σ.units) 1 RankCircuits.Cash.Proof.eps))
                    have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q71 q78) (RankCircuits.Cash.Proof.normNeg _ _ _ q66 q79) q81
                    have q83 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge σ.units (P.s.G ^ 9) (@Schedule.few P B r σ)
                    have q85 := @RankCircuits.Cash.Rules.castNatPow ℝ q12 P.s.l 2
                    have q86 := RankCircuits.Cash.Proof.preB (Nat.cast P.s.l) _ _ _ 1 1 q13
                    have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                    have q88 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q87
                    have q89 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Nat.cast k)
                    have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q85 q88) (RankCircuits.Cash.Proof.normNeg _ _ _ q89 q90) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q92 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge k (P.s.l ^ 2) hk
                    have q94 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail q72 _ 64 _ q8)) 0 55 _ 55 _ _ (Grains.Proof.nil q2) rfl
                    let q95 := RankCircuits.Cash.Proof.pre q2 55 RankCircuits.Cash.Proof.eps
                    have q96 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 55000000 RankCircuits.Cash.Proof.eps q95 q94 rfl
                    have q97 := Grains.Proof.step _ _ _ q6 q7 9 0 _ 3519999991 RankCircuits.Cash.Proof.eps q95 q96 rfl
                    have q98 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 112639999712 q80 q95 q97 rfl
                    have q99 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3604479990784 q80 q95 q98 rfl
                    have q100 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 3604479990784 q80 q95 q99 rfl
                    let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                    have q102 := Grains.Proof.repay 1000000 3604479990784 13 q80 q95 (RankCircuits.Cash.Proof.node q101 (RankCircuits.Cash.Proof.leaf
                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q80)) (Grains.Proof.b_one 1000000 rfl) q100 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q103 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                    have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q95) rfl
                    have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q80) rfl
                    let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q95
                    let q107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80
                    have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@RankCircuits.Cash.Proof.aj ℝ q12 q106 q107)
                    have q109 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q102 q103 q108
                    have q110 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 3520000000 RankCircuits.Cash.Proof.eps q95 q96 rfl
                    have q111 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                      (Scale.grain P.s))))) 0 0 _ 112640000000 RankCircuits.Cash.Proof.eps q95 q110 rfl
                    have q112 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 2 0 _ 3604479999998 RankCircuits.Cash.Proof.eps q95 q111 rfl
                    let q113 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 2 RankCircuits.Cash.Proof.eps
                    have q114 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 3604479999998 q113 q95 q112 rfl
                    have q115 := Grains.Proof.repay 1000000 3604479999998 13 q113 q95 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q113) q101) (Grains.Proof.b_one 1000000 rfl) q114 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q101)
                    have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q113) rfl
                    let q117 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113
                    have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q116 q104 (@RankCircuits.Cash.Proof.aj ℝ q12 q117 q106)
                    have q119 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q115 q103 q118
                    have q120 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q95 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                    let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q95
                    have q122 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.aj ℝ q12 q117 q121)
                    have q123 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q117 q121) q107
                    have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q122 q123
                    have q125 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q109 q119 q124
                    have q126 := Grains.Proof.pre_pos _ 55 _ q10 Grains.Proof.eps_pos
                    have q127 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q126 rfl
                    have q128 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q95 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                    have q129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.aj ℝ q12 q117 q101)
                    have q130 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q117 q101) q107
                    have q131 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q129 q130
                    have q132 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q125 q127 q131
                    have q134 := fun (q1 : ¬(Nat.cast i + Nat.cast k) * q2 ^ 45 ≤ q2 ^ 100) => have q54 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q53 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                      have q64 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q54 q63 :); have q70 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q64 (RankCircuits.Cash.Proof.certify _ _ _ _ q69 q65)
                      (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q68 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                      have q84 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q70 (RankCircuits.Cash.Proof.certify _ _ _ _ q82 q83) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                      (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q79 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                      have q93 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q84 (RankCircuits.Cash.Proof.certify _ _ _ _ q91 q92) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                      (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q90 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                      have q133 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q93 q132 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q107 _ _ _
                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ q117 q101 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q113 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q95 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ q80 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q133 :)
                    exact Classical.byContradiction q134))

theorem Checkpoint.near (h : s.Checkpoint σ i j k x c)
    (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) : s.Near x :=
  (h.close_enough hi hk).mono (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : ℝ := Nat.cast (Scale.T P.s)
                                   have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                   have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                   have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                   have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                   have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                   have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                                   have q11 := Grains.Proof.pre_pos _ 100 _ q10 Grains.Proof.eps_pos
                                   let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q13 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                                   have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q13) rfl
                                   have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q14
                                   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q13) rfl
                                   have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q16
                                   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q13) rfl
                                   have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q13) rfl
                                   have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q13) rfl
                                   have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q13) rfl
                                   have q25 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q24
                                   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q13) rfl
                                   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q13) rfl
                                   have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                                   have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 200 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q31 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 100 _ _ q29 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                     (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 100 100 q13) rfl)) q30
                                   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q29 q31 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                   let q34 := RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps
                                   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q34) rfl
                                   have q36 := RankCircuits.Cash.Proof.preB q2 _ _ _ 100 100 q13
                                   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
                                   have q38 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q35 q37 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                   have q40 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 100 _ 100 _ _ (Grains.Proof.nil q2) rfl
                                   have q41 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q34 q40 rfl
                                   have q42 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 6400000000 RankCircuits.Cash.Proof.eps q34 q41 rfl
                                   have q43 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                     (Scale.grain P.s))))) 0 0 _ 204800000000 RankCircuits.Cash.Proof.eps q34 q42 rfl
                                   have q44 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q34 q43 rfl
                                   have q45 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q34 q44 rfl
                                   let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                                   have q47 := Grains.Proof.repay 1000000 6553600000000 13 RankCircuits.Cash.Proof.eps q34 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q46) (Grains.Proof.b_one 1000000 rfl) q45 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q48 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q13 rfl
                                   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q34) rfl
                                   have q51 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                     ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)
                                   have q52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q50 q51
                                   have q53 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q47 q48 q52
                                   have q54 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q11 rfl
                                   have q55 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q46
                                   have q56 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q34 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                   have q57 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q53 q54 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q56 q55)
                                   have q59 := fun (q1 : ¬q2 ^ 100 ≤ q2 ^ 200) => have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                     have q39 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q33 q38 :); have q58 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q57
                                     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q46 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                     (RankCircuits.Cash.Proof.hfalse q58 :)
                                   exact Classical.byContradiction q59))

set_option maxHeartbeats 4000000 in
theorem haze_le (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) :
    haze σ i k ≤ σ.tank / (P.s.G : ℝ)^48 := by
  unfold haze
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Schedule.tank σ
   let q3 : ℝ := Nat.cast P.s.G
   let q4 := q3 ^ 60
   let q5 := q3 ^ 48
   have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
   have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11)
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q11))
   have q14 := Grains.Proof.pre_pos _ 12 _ q13 Grains.Proof.eps_pos
   let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q16 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
   let q17 : ℝ := Nat.cast (Scale.T P.s)
   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 1 1 q16) rfl
   have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q18
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 2 1 q16) rfl
   have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q17) q20
   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 3 3 q16) rfl
   have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 6 6 q16) rfl
   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
   let q26 := RankCircuits.Cash.Proof.pre q17 12 RankCircuits.Cash.Proof.eps
   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (@Schedule.tank_ge P B r σ)
   have q30 := Grains.Proof.step _ _ _ q9 q10 9 12 _ 3 _ _ (Grains.Proof.nil q3) rfl
   let q31 := RankCircuits.Cash.Proof.pre q3 9 RankCircuits.Cash.Proof.eps
   let q32 := RankCircuits.Cash.Proof.pre q3 12 RankCircuits.Cash.Proof.eps
   have q33 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 96 q31 q32 q30 rfl
   have q34 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 3072 q31 q32 q33 rfl
   have q35 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 3072 q31 q32 q34 rfl
   let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q37 := Grains.Proof.repay 1000000 3072 13 q31 q32 (RankCircuits.Cash.Proof.node q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q31))
     (Grains.Proof.b_one 1000000 rfl) q35 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q38 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q32) rfl
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q31) rfl
   let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32
   let q42 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q40 (@RankCircuits.Cash.Proof.aj ℝ q15 q41 q42)
   have q44 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q37 q38 q43
   have q45 := Grains.Proof.step _ _ _ q9 q10 0 12 _ 12 _ _ (Grains.Proof.nil q3) rfl
   have q46 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 384 RankCircuits.Cash.Proof.eps q32 q45 rfl
   have q47 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 2 0 _ 12286 RankCircuits.Cash.Proof.eps q32 q46 rfl
   let q48 : ℝ := Nat.cast P.s.l
   let q49 := RankCircuits.Cash.Proof.pre q48 2 RankCircuits.Cash.Proof.eps
   have q50 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 12286 q49 q32 q47 rfl
   have q51 := Grains.Proof.repay 1000000 12286 13 q49 q32 (RankCircuits.Cash.Proof.node q36 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q49))
     (Grains.Proof.b_one 1000000 rfl) q50 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q36)
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q49) rfl
   let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
   have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q52 (@RankCircuits.Cash.Proof.aj ℝ q15 q41 q53)
   have q55 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q51 q38 q54
   have q56 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q32 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32
   have q58 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.aj ℝ q15 q57 q53)
   have q59 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q57 q53) q42
   have q60 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 q55 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q58 q59)
   have q61 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ q48 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 12288 RankCircuits.Cash.Proof.eps q32 q46 rfl
   have q62 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 12288 RankCircuits.Cash.Proof.eps q32 q61 rfl
   have q63 := Grains.Proof.repay 1000000 12288 13 RankCircuits.Cash.Proof.eps q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q36) (Grains.Proof.b_one 1000000 rfl) q62 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q36)
   have q64 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q41
   have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) q16 rfl
   have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q39 q64
   have q67 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q63 q38 q66
   have q68 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q32 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q69 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32
   have q70 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q68 (@RankCircuits.Cash.Proof.aj ℝ q15 q69 q53)
   let q71 := RankCircuits.Cash.Proof.node q69 q53
   have q72 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q71
   have q73 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q71) q42
   have q74 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q70 q72) q73
   have q75 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q60 q67 q74
   have q76 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q32 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q77 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q76 (@RankCircuits.Cash.Proof.aj ℝ q15 q36 q53)
   let q78 := RankCircuits.Cash.Proof.node q36 q53
   have q79 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q78
   have q80 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q78) q42
   have q81 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q77 q79) q80
   have q82 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q75 (@Grains.Proof.pos _ q32 (@Grains.Proof.pre_pos q3 12 _ (Grains.Proof.lower _ _ _ q9 q10) Grains.Proof.eps_pos) rfl) q81
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q26) rfl
   have q84 := RankCircuits.Cash.Proof.preR q3 _ _ _ 12 (@RankCircuits.Cash.Proof.epsR ℝ q15 q26)
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q84 rfl
   have q86 := RankCircuits.Cash.Proof.preR q48 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q15 q26)
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 12 q26)
   let q89 := RankCircuits.Cash.Proof.pre q48 2 q26
   let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q91 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q85 q87 (@RankCircuits.Cash.Proof.ajs ℝ q15 q88 q90)
   let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   let q93 := RankCircuits.Cash.Proof.node q90 q88
   have q94 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q83 q91 (@RankCircuits.Cash.Proof.aj ℝ q15 q92 q93)
   let q95 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q95) rfl
   have q97 := RankCircuits.Cash.Proof.preR q3 _ _ _ 12 (@RankCircuits.Cash.Proof.epsR ℝ q15 q95)
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   have q99 := RankCircuits.Cash.Proof.preR q48 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q15 q95)
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
   let q101 := RankCircuits.Cash.Proof.pre q3 12 q95
   let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
   let q103 := RankCircuits.Cash.Proof.pre q48 2 q95
   let q104 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103
   have q105 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q98 q100 (@RankCircuits.Cash.Proof.aj ℝ q15 q102 q104)
   let q106 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q95
   let q107 := RankCircuits.Cash.Proof.node q102 q104
   have q108 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q96 q105 (@RankCircuits.Cash.Proof.aj ℝ q15 q106 q107)
   have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q108 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q110 := RankCircuits.Cash.Proof.preR q3 _ _ _ 9 (@RankCircuits.Cash.Proof.epsR ℝ q15 q26)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q110 rfl
   have q112 := RankCircuits.Cash.Proof.preR q3 _ _ _ 9 (@RankCircuits.Cash.Proof.epsR ℝ q15 q95)
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q112 rfl
   let q114 := RankCircuits.Cash.Proof.pre q3 9 q26
   let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   let q116 := RankCircuits.Cash.Proof.pre q3 9 q95
   let q117 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q116
   have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q113 (@RankCircuits.Cash.Proof.ajs ℝ q15 q115 q117)
   have q119 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q92 q93) (RankCircuits.Cash.Proof.node q106 q107)) (RankCircuits.Cash.Proof.node q117 q115)
   have q120 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q109 q118 q119
   have q121 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 q82 q120
   have q122 := Grains.Proof.pre_pos _ 9 _ (Grains.Proof.lower _ _ _ q9 q10) Grains.Proof.eps_pos
   have q123 := Grains.Proof.pre_pos _ 48 _ (Grains.Proof.lower _ _ _ q9 q10) Grains.Proof.eps_pos
   have q124 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q15 σ.units)
   let q125 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q126 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q125)
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 (@Eq.refl Bool true)
   have q128 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q4⁻¹)) q127
   have q129 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q2 q4) q128
   let q130 := RankCircuits.Cash.Proof.pre q2 1 q125
   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q130) (@Eq.refl Bool true)
   have q132 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q125)
   let q133 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps
   let q134 := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 q125
   have q135 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q133 q125 q134 1 q132
   have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 (@Eq.refl Bool true)
   let q137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   let q138 := RankCircuits.Cash.Proof.pre q2 1 q134
   let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138
   have q140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q136 (@RankCircuits.Cash.Proof.aj ℝ q15 q137 q139)
   have q141 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q125)
   let q142 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps
   let q143 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q125
   have q144 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q142 q125 q143 1 q141
   have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 (@Eq.refl Bool true)
   let q146 := RankCircuits.Cash.Proof.pre q2 1 q143
   have q147 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q137 q139) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q146)
   have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q140 q145 q147
   have q149 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q129 q148
   let q150 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q151 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q150)
   have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 (@Eq.refl Bool true)
   have q153 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q5⁻¹)) q152
   have q154 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q2 q5) q153
   let q155 := RankCircuits.Cash.Proof.pre q2 1 q150
   have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q157 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q149 (RankCircuits.Cash.Proof.normNeg _ _ _ q154 q156) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q159 := Grains.Proof.pre_pos _ 60 _ (Grains.Proof.lower _ _ _ q9 q10) Grains.Proof.eps_pos
   have q160 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q130 RankCircuits.Cash.Proof.eps q130 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q130)
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 (@Eq.refl Bool true)
   have q162 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q138 RankCircuits.Cash.Proof.eps q138 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q138)
   have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q162 (@Eq.refl Bool true)
   let q164 := RankCircuits.Cash.Proof.pre q3 60 q130
   let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164
   let q166 := RankCircuits.Cash.Proof.pre q3 60 q138
   let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q166
   have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q163 (@RankCircuits.Cash.Proof.aj ℝ q15 q165 q167)
   have q169 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q155 RankCircuits.Cash.Proof.eps q155 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q155)
   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q169 (@Eq.refl Bool true)
   have q171 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q146 RankCircuits.Cash.Proof.eps q146 60 (@RankCircuits.Cash.Proof.epsR ℝ q15 q146)
   have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 (@Eq.refl Bool true)
   let q173 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 60 q155)
   let q174 := RankCircuits.Cash.Proof.pre q3 60 q146
   let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
   have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q172 (@RankCircuits.Cash.Proof.ajs ℝ q15 q173 q175)
   have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q176 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q16) rfl
   have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q16) rfl
   have q181 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3)) q180
   have q182 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q179
   have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q16) rfl
   have q184 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q182 q183
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q16) rfl
   have q186 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q184 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q185
   have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q16) rfl
   have q188 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q186 q187
   have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q16) rfl
   have q190 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q189
   have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q16) rfl
   have q192 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q190 q191
   have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 30 q16) rfl
   have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q192 q193
   have q195 := RankCircuits.Cash.Proof.preL q3 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q125)
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q195 rfl
   have q197 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 60 q125)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q198 := Grains.Proof.invert _ _ _ _ _ q194 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q159 rfl) q196 q197
   have q199 := @RankCircuits.Cash.Proof.preR ℝ _ (Nat.cast i) q125 RankCircuits.Cash.Proof.eps q125 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q125)
   have q200 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q125 q133 q134 1 q199
   let q201 := RankCircuits.Cash.Proof.pre q2 1 q133
   have q202 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q125 q201 q138 60 q200
   have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q202 rfl
   have q204 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q125)
   have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 60 q204) rfl
   let q206 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q166
   let q207 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q164
   have q208 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q203 q205 (@RankCircuits.Cash.Proof.ajs ℝ q15 q206 q207)
   have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q201) (@Eq.refl Bool true)
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q95) rfl
   let q211 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q201
   let q212 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q95
   have q213 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q209 q210 (@RankCircuits.Cash.Proof.aj ℝ q15 q211 q212)
   let q214 := RankCircuits.Cash.Proof.node q211 q207
   let q215 := RankCircuits.Cash.Proof.node q212 q206
   have q216 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q211 q207) (@RankCircuits.Cash.Proof.aj ℝ q15 q212 q206) (@RankCircuits.Cash.Proof.aj ℝ q15 q214 q215)
   have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q208 q216
   have q218 := RankCircuits.Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q125)
   have q219 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q125 q142 q143 1 q218
   let q220 := RankCircuits.Cash.Proof.pre q2 1 q142
   have q221 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q125 q220 q146 60 q219
   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q221 (@Eq.refl Bool true)
   have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q220) (@Eq.refl Bool true)
   let q224 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q220
   let q225 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174
   have q226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q222 (@RankCircuits.Cash.Proof.aj ℝ q15 q224 q225)
   have q227 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q217 q226 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q229 := @RankCircuits.Cash.Proof.right1 ℝ _ q211 q207 q165 RankCircuits.Cash.Proof.z q211 q228 (@RankCircuits.Cash.Proof.azr ℝ q15 q211)
   have q230 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q231 := @RankCircuits.Cash.Proof.right1 ℝ _ q212 q206 q167 RankCircuits.Cash.Proof.z q212 q230 (@RankCircuits.Cash.Proof.azr ℝ q15 q212)
   let q232 := RankCircuits.Cash.Proof.node q211 q212
   have q233 := @RankCircuits.Cash.Proof.both ℝ _ q165 q167 q214 q215 q211 q212 q232 q229 q231 (@RankCircuits.Cash.Proof.aj ℝ q15 q211 q212)
   have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q235 := @RankCircuits.Cash.Proof.left0 ℝ _ q175 q173 q225 RankCircuits.Cash.Proof.z q173 q234 (@RankCircuits.Cash.Proof.azl ℝ q15 q173)
   let q236 := RankCircuits.Cash.Proof.node q224 q173
   have q237 := @RankCircuits.Cash.Proof.right1 ℝ _ q224 q225 (RankCircuits.Cash.Proof.node q175 q173) q173 q236 q235 (@RankCircuits.Cash.Proof.aj ℝ q15 q224 q173)
   have q238 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q233 q237 (@RankCircuits.Cash.Proof.aj ℝ q15 q232 q236)
   have q240 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q201 RankCircuits.Cash.Proof.eps q201 48 (@RankCircuits.Cash.Proof.epsR ℝ q15 q201)
   have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q240 (@Eq.refl Bool true)
   have q242 := RankCircuits.Cash.Proof.preR q3 _ _ _ 48 (@RankCircuits.Cash.Proof.epsR ℝ q15 q95)
   have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl
   have q244 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 48 q201)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 48 q95))
   have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q241 q243 q244
   have q246 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q220 RankCircuits.Cash.Proof.eps q220 48 (@RankCircuits.Cash.Proof.epsR ℝ q15 q220)
   have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q246 (@Eq.refl Bool true)
   have q248 := RankCircuits.Cash.Proof.preB q3 _ _ _ 60 48 (@RankCircuits.Cash.Proof.epsR ℝ q15 q155)
   have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q248 rfl
   let q250 := RankCircuits.Cash.Proof.pre q3 108 q155
   have q251 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 48 q220)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q250)
   have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q249 q251
   have q253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q252 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q16) rfl
   have q256 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 6 _ q36 q184 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ q32 _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 6 6 q16)
     (@Eq.refl Bool true))) q255
   have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 24 q16) rfl
   have q258 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q256 q257
   have q259 := RankCircuits.Cash.Proof.preL q3 _ _ _ 48 (@RankCircuits.Cash.Proof.epsL ℝ q15 q150)
   have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 rfl
   have q261 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 48 q150)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q262 := Grains.Proof.invert _ _ _ _ _ q258 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q123 rfl) q260 q261
   have q263 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q150 RankCircuits.Cash.Proof.eps q150 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q150)
   have q264 := @RankCircuits.Cash.Proof.preB ℝ _ q3 q150 q95 q155 48 60 q263
   have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q264 (@Eq.refl Bool true)
   let q266 := RankCircuits.Cash.Proof.pre q3 60 q95
   have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q266) (@Eq.refl Bool true)
   have q268 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q266) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250)
   have q269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q265 q268
   let q271 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast σ.units) 1 RankCircuits.Cash.Proof.eps
   have q272 := RankCircuits.Cash.Proof.preR (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q271)
   have q273 := RankCircuits.Cash.Proof.preR q3 _ _ _ 48 (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q272)
   have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
   have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q271 q95 _ 48 (@RankCircuits.Cash.Proof.preR ℝ _ q2 q271 _ q271 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q271))) rfl
   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 q271 q95 _ 60 (@RankCircuits.Cash.Proof.preR ℝ _ q2 q271 _ q271 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q271))) rfl
   let q277 := RankCircuits.Cash.Proof.pre q2 1 q271
   let q278 := RankCircuits.Cash.Proof.pre q3 48 q277
   let q279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q278
   let q280 := RankCircuits.Cash.Proof.pre q3 60 q277
   let q281 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q280
   have q282 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q275 q276 (@RankCircuits.Cash.Proof.ajs ℝ q15 q279 q281)
   have q283 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q274 q282 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q284 := RankCircuits.Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q271)
   have q285 := RankCircuits.Cash.Proof.preR q3 _ _ _ 48 (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q284)
   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 (@Eq.refl Bool true)
   have q287 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q283 q286 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q289 := RankCircuits.Cash.Proof.preL q3 _ _ _ 48 (@RankCircuits.Cash.Proof.epsL ℝ q15 q277)
   have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q289 rfl
   have q291 := @RankCircuits.Cash.Proof.preB ℝ _ q3 RankCircuits.Cash.Proof.eps q277 q277 48 12 (@RankCircuits.Cash.Proof.epsL ℝ q15 q277)
   have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q291 (@Eq.refl Bool true)
   have q293 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q292 q290 (@RankCircuits.Cash.Proof.aj ℝ q15 q281 q279)
   let q294 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 q271)
   have q295 := RankCircuits.Cash.Proof.preL q3 _ _ _ 48 (@RankCircuits.Cash.Proof.epsL ℝ q15 q294)
   have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 (@Eq.refl Bool true)
   let q297 := RankCircuits.Cash.Proof.pre q3 48 q294
   let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q297
   let q299 := RankCircuits.Cash.Proof.node q281 q279
   have q300 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q296 q293 (@RankCircuits.Cash.Proof.aj ℝ q15 q298 q299)
   let q301 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q271)
   have q302 := RankCircuits.Cash.Proof.preL q3 _ _ _ 48 (@RankCircuits.Cash.Proof.epsL ℝ q15 q301)
   have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q302 (@Eq.refl Bool true)
   let q304 := RankCircuits.Cash.Proof.pre q3 48 q301
   have q305 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q298 q299) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q304)
   have q306 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q300 q303 q305
   have q308 := @RankCircuits.Cash.Rules.castNatPow ℝ q15 P.s.G 9
   have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q16) rfl
   have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q16) rfl
   have q311 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q181 q310
   have q312 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q311 q309
   have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q16) rfl
   have q314 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q312 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q313
   have q315 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (Nat.cast σ.units)
   have q316 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q271 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q317 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q271)
   have q318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q308 q314) (RankCircuits.Cash.Proof.normNeg _ _ _ q315 q316) q317
   have q319 := @RankCircuits.Cash.Proof.sendCmp ℝ q15 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge σ.units (P.s.G ^ 9) (@Schedule.few P B r σ)
   have q320 := RankCircuits.Cash.Proof.certify _ _ _ _ q318 q319
   have q321 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q271)
   have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 60 q321) rfl
   have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 48 q321) rfl
   let q324 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q278
   let q325 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q280
   have q326 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q323 q322 (@RankCircuits.Cash.Proof.ajs ℝ q15 q324 q325)
   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q273 rfl
   let q328 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q297
   let q329 := RankCircuits.Cash.Proof.node q325 q324
   have q330 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q327 q326 (@RankCircuits.Cash.Proof.aj ℝ q15 q328 q329)
   have q331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q285 rfl
   let q332 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q304
   have q333 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q328 q329) q332
   have q334 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q330 q331 q333
   have q335 := RankCircuits.Cash.Proof.preB q3 _ _ _ 9 48 (@RankCircuits.Cash.Proof.epsL ℝ q15 q201)
   have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q335 rfl
   have q337 := RankCircuits.Cash.Proof.preB q3 _ _ _ 9 48 (@RankCircuits.Cash.Proof.epsL ℝ q15 q95)
   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q337 rfl
   have q339 := RankCircuits.Cash.Proof.preB q3 _ _ _ 9 60 (@RankCircuits.Cash.Proof.epsL ℝ q15 q95)
   have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q339 rfl
   let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 57 q95)
   let q342 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 69 q95)
   have q343 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q338 q340 (@RankCircuits.Cash.Proof.aj ℝ q15 q341 q342)
   let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 57 q201)
   let q345 := RankCircuits.Cash.Proof.node q341 q342
   have q346 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q336 q343 (@RankCircuits.Cash.Proof.ajs ℝ q15 q344 q345)
   have q347 := RankCircuits.Cash.Proof.preB q3 _ _ _ 9 48 (@RankCircuits.Cash.Proof.epsL ℝ q15 q220)
   have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q347 rfl
   let q349 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 57 q220)
   have q350 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.node q345 q344) q349
   have q351 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q346 q348 q350
   let q352 := RankCircuits.Cash.Proof.node q349 q328
   have q353 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q328 q349) (@RankCircuits.Cash.Proof.aj ℝ q15 q352 q329)
   let q354 := RankCircuits.Cash.Proof.node q342 q332
   have q355 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q332 q342) (@RankCircuits.Cash.Proof.aj ℝ q15 q341 q354)
   let q356 := RankCircuits.Cash.Proof.node q341 q354
   have q357 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q355 (@RankCircuits.Cash.Proof.aj ℝ q15 q356 q344)
   have q358 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q352 q329) (RankCircuits.Cash.Proof.node q356 q344)
   have q359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q353 q357 q358
   have q360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q334 q351 q359
   have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q295 rfl
   have q363 := RankCircuits.Cash.Proof.preB q3 _ _ _ 48 9 (@RankCircuits.Cash.Proof.epsL ℝ q15 q220)
   have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q363 rfl
   have q365 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q364 q362 (@RankCircuits.Cash.Proof.aj ℝ q15 q349 q328)
   have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q289 rfl
   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q291 rfl
   have q368 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q367 q366 (@RankCircuits.Cash.Proof.aj ℝ q15 q325 q324)
   have q369 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q365 q368 (@RankCircuits.Cash.Proof.aj ℝ q15 q352 q329)
   have q370 := RankCircuits.Cash.Proof.preB q3 _ _ _ 48 9 (@RankCircuits.Cash.Proof.epsL ℝ q15 q95)
   have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q370 rfl
   have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q302 rfl
   have q373 := RankCircuits.Cash.Proof.preB q3 _ _ _ 48 21 (@RankCircuits.Cash.Proof.epsL ℝ q15 q95)
   have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q373 rfl
   have q375 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q374 q372 (@RankCircuits.Cash.Proof.aj ℝ q15 q342 q332)
   have q376 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q371 q375 (@RankCircuits.Cash.Proof.aj ℝ q15 q341 q354)
   have q377 := RankCircuits.Cash.Proof.preB q3 _ _ _ 48 9 (@RankCircuits.Cash.Proof.epsL ℝ q15 q201)
   have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q377 rfl
   have q379 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q376 q378 (@RankCircuits.Cash.Proof.aj ℝ q15 q356 q344)
   have q380 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q369 q379 q358
   have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q383 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 21 q95)
   have q384 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q382 (@RankCircuits.Cash.Proof.azr ℝ q15 q383)
   let q385 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   have q386 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q384 (@RankCircuits.Cash.Proof.aj ℝ q15 q385 q383)
   let q387 := RankCircuits.Cash.Proof.node q385 q383
   let q388 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 9 q201)
   have q389 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q386 (@RankCircuits.Cash.Proof.aj ℝ q15 q387 q388)
   have q390 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q294 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q391 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 9 q220)
   have q392 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q390 (@RankCircuits.Cash.Proof.azr ℝ q15 q391)
   have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q277 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q394 := @RankCircuits.Cash.Proof.azl ℝ q15 RankCircuits.Cash.Proof.z
   have q395 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre q3 12 q277) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q395 q393 q394
   have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q392 q396 (@RankCircuits.Cash.Proof.azr ℝ q15 q391)
   let q398 := RankCircuits.Cash.Proof.node q387 q388
   have q399 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q389 (@RankCircuits.Cash.Proof.aj ℝ q15 q391 q398)
   have q401 := RankCircuits.Cash.Proof.preL q3 _ _ _ 9 (@RankCircuits.Cash.Proof.epsL ℝ q15 q201)
   have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q401 rfl
   have q403 := RankCircuits.Cash.Proof.preL q3 _ _ _ 9 (@RankCircuits.Cash.Proof.epsL ℝ q15 q95)
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q403 rfl
   have q405 := RankCircuits.Cash.Proof.preB q3 _ _ _ 9 12 (@RankCircuits.Cash.Proof.epsL ℝ q15 q95)
   have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q405 rfl
   have q407 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q404 q406 (@RankCircuits.Cash.Proof.aj ℝ q15 q385 q383)
   have q408 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q402 q407 (@RankCircuits.Cash.Proof.ajs ℝ q15 q388 q387)
   have q409 := RankCircuits.Cash.Proof.preL q3 _ _ _ 9 (@RankCircuits.Cash.Proof.epsL ℝ q15 q220)
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 rfl
   have q411 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q408 q410 (@RankCircuits.Cash.Proof.ajs ℝ q15 q398 q391)
   have q413 := @RankCircuits.Cash.Rules.castNatPow ℝ q15 P.s.l 2
   have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q48 _ _ _ 1 1 q16) rfl
   have q415 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q48 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q48)) q414
   have q416 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (Nat.cast k)
   have q417 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q418 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q413 q415) (RankCircuits.Cash.Proof.normNeg _ _ _ q416 q417) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q419 := @RankCircuits.Cash.Proof.sendCmp ℝ q15 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge k (P.s.l ^ 2) hk
   have q420 := RankCircuits.Cash.Proof.certify _ _ _ _ q418 q419
   have q421 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q142)
   have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q421 rfl
   have q423 := RankCircuits.Cash.Proof.preL q17 _ _ _ 12 (@RankCircuits.Cash.Proof.epsL ℝ q15 q142)
   have q424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q423 rfl
   let q425 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q17 12 q142)
   let q426 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q220
   have q427 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q424 q422 (@RankCircuits.Cash.Proof.ajs ℝ q15 q425 q426)
   have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
   have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
   let q430 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   let q431 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
   have q432 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q428 q429 (@RankCircuits.Cash.Proof.aj ℝ q15 q430 q431)
   have q433 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q430 q431) (RankCircuits.Cash.Proof.node q426 q425)
   have q434 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q432 q427 q433
   have q435 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q420 q434
   have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q220 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q437 := @RankCircuits.Cash.Proof.right0 ℝ _ q426 q425 q224 RankCircuits.Cash.Proof.z q425 q436 (@RankCircuits.Cash.Proof.azl ℝ q15 q425)
   let q438 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q101
   let q439 := RankCircuits.Cash.Proof.node q438 q431
   have q440 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q438 q431) (@RankCircuits.Cash.Proof.aj ℝ q15 q212 q439)
   let q441 := RankCircuits.Cash.Proof.node q211 q430
   let q442 := RankCircuits.Cash.Proof.node q212 q439
   have q443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q211 q430) q440 (@RankCircuits.Cash.Proof.aj ℝ q15 q441 q442)
   have q444 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q441 q442) q425
   have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q443 q437 q444
   have q447 := @RankCircuits.Cash.Proof.sendCmp ℝ q15 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge i σ.units hi
   have q448 := @RankCircuits.Cash.Proof.normAtom ℝ q15 (Nat.cast i)
   have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q450 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q315 (RankCircuits.Cash.Proof.normNeg _ _ _ q448 q449) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q451 := RankCircuits.Cash.Proof.certify _ _ _ _ q450 q447
   have q452 := RankCircuits.Cash.Proof.preL q17 _ _ _ 12 (@RankCircuits.Cash.Proof.epsL ℝ q15 q271)
   have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q452 rfl
   have q454 := RankCircuits.Cash.Proof.preL q17 _ _ _ 12 (@RankCircuits.Cash.Proof.epsL ℝ q15 q133)
   have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q454 rfl
   let q456 := RankCircuits.Cash.Proof.pre q17 12 q271
   let q457 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q456
   let q458 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q17 12 q133)
   have q459 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q453 q455 (@RankCircuits.Cash.Proof.aj ℝ q15 q457 q458)
   have q460 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q271)
   have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q460 rfl
   have q462 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q133)
   have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q462 rfl
   let q464 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q277
   let q465 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q201
   have q466 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q461 q463 (@RankCircuits.Cash.Proof.ajs ℝ q15 q464 q465)
   let q467 := RankCircuits.Cash.Proof.node q465 q457
   let q468 := RankCircuits.Cash.Proof.node q464 q458
   have q469 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q457 q465) (@RankCircuits.Cash.Proof.ajs ℝ q15 q458 q464) (@RankCircuits.Cash.Proof.aj ℝ q15 q467 q468)
   have q470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q459 q466 q469
   have q471 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q451 q470
   have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q452 rfl
   have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q460 rfl
   let q474 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q456
   let q475 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q277
   have q476 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@RankCircuits.Cash.Proof.aj ℝ q15 q474 q475)
   have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q110 rfl
   have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
   let q479 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114
   have q480 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q477 q478 (@RankCircuits.Cash.Proof.ajs ℝ q15 q479 q385)
   let q481 := RankCircuits.Cash.Proof.node q385 q479
   have q482 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q474 q475) q481
   have q483 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q476 q480 q482
   have q484 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q320 q483
   have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q456 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q486 := @RankCircuits.Cash.Proof.left1 ℝ _ q465 q457 q474 RankCircuits.Cash.Proof.z q465 q485 (@RankCircuits.Cash.Proof.azr ℝ q15 q465)
   have q487 := @RankCircuits.Cash.Proof.left0 ℝ _ q464 q458 q475 RankCircuits.Cash.Proof.z q458 q393 (@RankCircuits.Cash.Proof.azl ℝ q15 q458)
   let q488 := RankCircuits.Cash.Proof.node q465 q458
   have q489 := @RankCircuits.Cash.Proof.both ℝ _ q467 q468 q474 q475 q465 q458 q488 q486 q487 (@RankCircuits.Cash.Proof.aj ℝ q15 q465 q458)
   have q490 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q489 (@RankCircuits.Cash.Proof.aj ℝ q15 q488 q481)
   have q491 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q471 q484 q490
   have q492 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q493 := @RankCircuits.Cash.Proof.left0 ℝ _ q211 q430 q465 RankCircuits.Cash.Proof.z q430 q492 (@RankCircuits.Cash.Proof.azl ℝ q15 q430)
   let q494 := RankCircuits.Cash.Proof.node q458 q438
   have q495 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q438 q458) (@RankCircuits.Cash.Proof.aj ℝ q15 q494 q431)
   let q496 := RankCircuits.Cash.Proof.node q494 q431
   have q497 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q495 (@RankCircuits.Cash.Proof.aj ℝ q15 q212 q496)
   let q498 := RankCircuits.Cash.Proof.node q212 q496
   have q499 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q493 q497 (@RankCircuits.Cash.Proof.aj ℝ q15 q430 q498)
   let q500 := RankCircuits.Cash.Proof.node q479 q425
   have q501 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q15 q425 q479) (@RankCircuits.Cash.Proof.aj ℝ q15 q385 q500)
   have q502 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q430 q498) (RankCircuits.Cash.Proof.node q385 q500)
   have q503 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q499 q501 q502
   have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q507 := @RankCircuits.Cash.Proof.right1 ℝ _ q458 q438 q102 RankCircuits.Cash.Proof.z q458 q506 (@RankCircuits.Cash.Proof.azr ℝ q15 q458)
   have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q509 := @RankCircuits.Cash.Proof.both ℝ _ q102 q104 q494 q431 q458 RankCircuits.Cash.Proof.z q458 q507 q508 (@RankCircuits.Cash.Proof.azr ℝ q15 q458)
   have q510 := @RankCircuits.Cash.Proof.both ℝ _ q106 q107 q212 q496 RankCircuits.Cash.Proof.z q458 q458 q505 q509 (@RankCircuits.Cash.Proof.azl ℝ q15 q458)
   have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q512 := @RankCircuits.Cash.Proof.left0 ℝ _ q90 q88 q430 RankCircuits.Cash.Proof.z q88 q511 (@RankCircuits.Cash.Proof.azl ℝ q15 q88)
   let q513 := RankCircuits.Cash.Proof.node q92 q88
   have q514 := @RankCircuits.Cash.Proof.left1 ℝ _ q92 q93 q430 q88 q513 q512 (@RankCircuits.Cash.Proof.aj ℝ q15 q92 q88)
   have q515 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q514 q510 (@RankCircuits.Cash.Proof.aj ℝ q15 q513 q458)
   have q516 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q517 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q518 := @RankCircuits.Cash.Proof.right0 ℝ _ q479 q425 q115 RankCircuits.Cash.Proof.z q425 q517 (@RankCircuits.Cash.Proof.azl ℝ q15 q425)
   have q519 := @RankCircuits.Cash.Proof.both ℝ _ q117 q115 q385 q500 RankCircuits.Cash.Proof.z q425 q425 q516 q518 (@RankCircuits.Cash.Proof.azl ℝ q15 q425)
   have q520 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q513 q458) q425
   have q521 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q515 q519 q520
   have q523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q26) rfl
   have q524 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q84 rfl
   have q525 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q523 q524 (@RankCircuits.Cash.Proof.aj ℝ q15 q92 q88)
   have q526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q454 rfl
   have q527 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q525 q526 (@RankCircuits.Cash.Proof.aj ℝ q15 q513 q458)
   have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q423 rfl
   have q529 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q527 q528 q520
   have q531 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q451 q320 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q316 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q534 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q535 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q536 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q537 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q538 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q536 q537 q394
   have q539 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q535 q538 q394
   have q540 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q539 q534 q394
   have q542 := fun (q1 : ¬(1 + Nat.cast i + Nat.cast k) * (q2 / q4) ≤ q2 / q5) => have q158 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q157 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q178 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q158 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q159 rfl) q177 :); have q239 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q178
     (RankCircuits.Cash.Proof.heqMul _ _ _ q198 q227) q238 :); have q254 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q239 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q123 rfl) q253 :);
     have q270 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q254 (RankCircuits.Cash.Proof.heqMul _ _ _ q262 q269) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q250 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q288 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 q270 q287 :); have q307 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q123 rfl) q288 q306 :); have q361 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q320 q270 q360 :); have q381 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q123 rfl) q361 q380 :); have q400 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q307 q381 q399 :); have q412 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q122 rfl) q400 q411 :); have q446 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q412 q435 q445 :);
     have q504 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q446 q491 q503 :);
     have q522 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q121 q504 q521 :); have q530 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q14 rfl) q522 q529 :); have q532 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q530 q531 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q449
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q533 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q532 q420
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q417
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q541 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q533 q82 q540 :);
     (RankCircuits.Cash.Proof.hfalse q541 :)
   exact Classical.byContradiction q542)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
