-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Rate
public import OAI.NumberTheory.EllipticRank.Inv.Price.Fog

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

variable {α K I : Shape P.g}

/-- Discrepancy with rate error buffers; nonnegative under soundness and availability. -/
def delta (w : P.Wallet) (x y : Bundle P.W α) :=
  2 * w.q.diff x y - wr x - wr y + 10 * (we x + we y)

namespace Sound

variable (hw : Sound E w)
include hw

theorem delta_nn (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) :
    0 ≤ w.delta x y := by
  unfold delta
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q8 := @Db.Invariant.diff_comm _ α _ _ _ (invariant hw) x y
   have q13 := fun (q1 : ¬0 ≤ 2 * Db.diff w.q x y - wr x - wr y + 10 * (we x + we y)) => have q4 : (0 : ℝ) ≤ (we y) := ((@we_nn P α y) :); have q5 : ((wr y - we y) : ℝ) ≤ (Db.diff w.q x y) := ((diff_lower hw _ _ h) :);
     have q6 : ((2 * Db.diff w.q x y - wr x - wr y + 10 * (we x + we y)) : ℝ) < 0 := ((not_le.mp q1) :); have q7 : ((wr x - we x) : ℝ) ≤ (Db.diff w.q y x) := ((diff_lower hw _ _ (Has.swap h)) :);
     have q9 : ((Db.diff w.q x y) : ℝ) = (Db.diff w.q y x) := (q8 :); have q10 : ((Db.diff w.q x y) : ℝ) = (Db.diff w.q y x) := (q8 :); have q11 : (0 : ℝ) ≤ (we x) := ((@we_nn P α x) :);
     (lt_irrefl _ (by linear_combination q4 + (1 / 9) * q5 + (1 / 9) * q6 + (1 / 9) * q7 + (-(1 / 9)) * q10 + q11 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q13)

theorem delta_ge (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) :
    w.q.diff x y - wr y + we y ≤ w.delta x y := by
  unfold delta
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q8 := @Db.Invariant.diff_comm _ α _ _ _ (invariant hw) x y
   have q12 := fun (q1 : ¬Db.diff w.q x y - wr y + we y ≤ 2 * Db.diff w.q x y - wr x - wr y + 10 * (we x + we y)) => have q4 : (0 : ℝ) ≤ (we x) := ((@we_nn P α x) :);
     have q5 : ((2 * Db.diff w.q x y - wr x - wr y + 10 * (we x + we y)) : ℝ) < (Db.diff w.q x y - wr y + we y) := ((not_le.mp q1) :); have q6 : ((wr x - we x) : ℝ) ≤ (Db.diff w.q y x) := ((diff_lower hw _ _ (Has.swap h)) :);
     have q7 : (0 : ℝ) ≤ (we y) := ((@we_nn P α y) :); have q9 : ((Db.diff w.q x y) : ℝ) = (Db.diff w.q y x) := (q8 :); have q10 : ((Db.diff w.q x y) : ℝ) = (Db.diff w.q y x) := (q8 :);
     (lt_irrefl _ (by linear_combination q4 + (1 / 9) * q5 + (1 / 9) * q6 + q7 + (-(1 / 9)) * q10 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q12)

theorem delta_comm (x y : Bundle P.W α) : w.delta x y = w.delta y x := by
  unfold delta
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q4 := 2 * Db.diff w.q x y - wr x - wr y + 10 * (we x + we y)
   let q5 := 2 * Db.diff w.q y x - wr y - wr x + 10 * (we y + we x)
   have q6 := @Db.Invariant.diff_comm _ α _ _ _ (invariant hw) x y
   let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q8 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Db.diff w.q y x)
   have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Db.diff w.q x y)
   have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps))
   have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q8 (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q10) q11
   have q13 := @RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.eq _ _ _ q12 q6
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (wr y) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (wr y)) q15
   have q17 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps)
   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q17 rfl
   have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q8 q18
   have q20 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (wr y) 1 RankCircuits.Cash.Proof.eps))
   have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q16 q20
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (wr x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (wr x)) q22
   have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 q23 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q25 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (we y) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
     (we x) 1 RankCircuits.Cash.Proof.eps))
   have q26 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (we y)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 (we x)) q25
   have q27 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (we x) 1 RankCircuits.Cash.Proof.eps)
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q27 rfl
   have q29 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (we y) 1 RankCircuits.Cash.Proof.eps)
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q29 rfl
   have q31 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (we x) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre
     (we y) 1 RankCircuits.Cash.Proof.eps))
   have q32 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q28 q30 q31
   have q33 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 10) q26 q32
   have q34 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q24 q33 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q35 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps)
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q35 rfl
   have q37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q9 q36
   have q38 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (wr x) 1 RankCircuits.Cash.Proof.eps))
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q37 q23 q38
   have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q39 q16 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q41 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 10) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7
     (we x)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 (we y)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q32) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (wr y) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (wr x) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
   have q45 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q43 q44
   have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (we x) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (we y) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q49 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q47 q48 q44
   have q50 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q46 q49 q44
   have q51 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q45 q50 q44
   have q52 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps))
   have q53 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps))
   have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q43 q52) q53
   have q55 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps))
   have q56 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre
     (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps))
   have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q49 q55) q56
   have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 (RankCircuits.Cash.Proof.normNeg _ _ _ q41 q51) q57
   have q59 := fun (q14 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q4 q5) => RankCircuits.Cash.Proof.certify _ _ _ _ q58 q14
   have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q61 q43 q44
   have q63 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q62 q44
   have q64 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q63 q49 q44
   have q65 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps))
   have q66 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps))
   have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q43 q65) q66
   have q68 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps))
   have q69 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre
     (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps))
   have q70 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q67 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q49 q68) q69
   have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 (RankCircuits.Cash.Proof.normNeg _ _ _ q34 q64) q70
   have q72 := fun (q60 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q5 q4) => RankCircuits.Cash.Proof.certify _ _ _ _ q71 q60
   have q75 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps)
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q75 rfl
   have q77 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q77 rfl
   have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q56
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q75 rfl
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q77 rfl
   have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q81 q69
   have q83 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q13 q79) q82
   have q85 := fun (q74 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q y x) 1 RankCircuits.Cash.Proof.eps))
     (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (Db.diff w.q x y) 1 RankCircuits.Cash.Proof.eps)))) => have q84 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q74 q83
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q44) :); (RankCircuits.Cash.Proof.hfalse q84 :)
   have q86 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q75 rfl
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q77 rfl
   have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q88 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q92 := fun (q1 : ¬q4 = q5) => have q73 := (Or.imp q59 q72 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); have q90 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ (Or.resolve_left q73 q85) q86 q89 :);
     have q91 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q13 q90 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q44) :); (RankCircuits.Cash.Proof.hfalse q91 :)
   exact Classical.byContradiction q92)

theorem proj_exchange (x y : Bundle P.W (K.prod I))
    (h : w.Has (x.slots.prod y.slots)) (v) {a : ℝ} (ha : 0 ≤ a) :
    w.q.cost v (x.proj 0 a) ≤
      w.q.cost v (y.proj 0 a) + a * (w.q.diff x y - wr y + we y) := by
  let π (u : (K.prod I).Label) (j) := (u j).2
  refine hw.contaminate x y h v π ?_ a ha

  intro x₁ x₂ y₁ y₂ h₁ h₂
  have e : π x₁ - π y₁ = π x₂ - π y₂ := congrArg π h₂
  rw [h₁] at e
  exact sub_left_injective e

theorem rebate_nn (x : Bundle P.W (K.prod I)) (h : w.Has x.slots) (a : ℝ) :
    0 ≤ w.q.rebate a x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (P.wt_nn _)
    (sub_nonneg.mpr (hw.tap_cool x.ctx h _ (fun u j => (u j).2) a))

/-- Discrepancy controls rebate loss: one direction of projection read comparison
for hot, opposite direction for cold. -/
theorem rebate_exchange (x y : Bundle P.W (K.prod I))
    (h : w.Has (x.slots.prod y.slots)) :
    w.q.rebate P.s.B y ≤ w.q.rebate P.s.B x + (P.s.l : ℝ)^2 * w.delta x y := by
  have b := P.s.B_pos.le
  have wt : (∑ v, P.K.wt v) * (P.s.B * w.delta x y) ≤ (P.s.l : ℝ)^2 * w.delta x y := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw.delta_nn x y h)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
     have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q5 := Grains.Proof.pre_pos _ 1 _ q4 Grains.Proof.eps_pos
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (∑ v, P.K.wt v)
     have q8 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps)
     have q9 := RankCircuits.Cash.Proof.preL (∑ v, P.K.wt v) _ _ _ 1 q8
     have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
     have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q7 (@RankCircuits.Cash.Proof.normAtom ℝ q6 P.s.B) q10
     have q12 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q13 := RankCircuits.Cash.Proof.preB (Nat.cast P.s.l) _ _ _ 1 1 q12
     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q14
     have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q11 (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q16) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast P.s.l)
     have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (∑ v, P.K.wt v) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
       (∑ v, P.K.wt v) 1 RankCircuits.Cash.Proof.eps))
     have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q20) q21
     have q23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q22 (wt_le P)
     have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 P.s.B) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) b
     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q9 rfl
     have q26 := RankCircuits.Cash.Proof.preL (Nat.cast P.s.l) _ _ _ 1 q8
     have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
     have q28 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (∑ v, P.K.wt v) 1 (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps)))
     have q29 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q25 q27 q28
     have q30 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q23 q24 q29
     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q13 rfl
     have q33 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q32 q27 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 P.s.B) q35
     have q37 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
       (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps))
     have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q36 q37
     have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 (Scale.B_le P.s)
     have q41 := fun (q1 : (¬(∑ v, P.K.wt v) * P.s.B ≤ Nat.cast P.s.l ^ 2 :)) => have q18 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q31 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 q30 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
       (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q34 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q5 rfl) q31 q33 :);
       have q40 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q34 q39 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q35 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
       (RankCircuits.Cash.Proof.hfalse q40 :)
     exact Classical.byContradiction q41)
  refine le_trans ?_ (add_le_add le_rfl wt)
  unfold Db.rebate
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (P.wt_nn v)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := P.s.B
   let q3 := Db.cost w.q none (Bundle.proj y 0 q2)
   let q4 := Db.cost w.q (some v) (Bundle.proj y 0 q2)
   let q5 := Db.cost w.q none (Bundle.proj x 0 q2)
   let q6 := Db.cost w.q (some v) (Bundle.proj x 0 q2)
   let q7 := q5 - q6 + q2 * delta w x y
   let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q9 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
   have q10 := @RankCircuits.Cash.Proof.normNeg _ q8 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q8) q9
   have q11 := @RankCircuits.Cash.Proof.azr ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))
   have q12 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q10 q11
   have q13 := @RankCircuits.Cash.Proof.certify _ q8 RankCircuits.Cash.Proof.Kind.ge _ _ _ q12 b
   let q14 := RankCircuits.Cash.Proof.pre (we y) (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q15 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q14
   have q16 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 (we y)) q10 (@RankCircuits.Cash.Proof.azr ℝ q8 q15)
   have q17 := @RankCircuits.Cash.Proof.certify _ q8 RankCircuits.Cash.Proof.Kind.ge _ _ _ q16 (@we_nn P (Shape.prod K I) y)
   let q18 := RankCircuits.Cash.Proof.pre (we x) (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q19 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q18
   have q20 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 (we x)) q10 (@RankCircuits.Cash.Proof.azr ℝ q8 q19)
   have q21 := @RankCircuits.Cash.Proof.certify _ q8 RankCircuits.Cash.Proof.Kind.ge _ _ _ q20 (@we_nn P (Shape.prod K I) x)
   have q22 := @RankCircuits.Cash.Proof.hadd _ q8 _ _ _ _ _ q17 q21 (@RankCircuits.Cash.Proof.aj ℝ q8 q15 q19)
   have q23 := @RankCircuits.Cash.Proof.preL _ q8 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q14)
   have q24 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q25 := @RankCircuits.Cash.Proof.preL _ q8 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q18)
   have q26 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   let q27 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) q14
   let q28 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q27
   let q29 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) q18
   let q30 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q29
   have q31 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q24 q26 (@RankCircuits.Cash.Proof.aj ℝ q8 q28 q30)
   have q32 := @RankCircuits.Cash.Proof.hmul _ q8 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q13 q22 q31
   have q33 := @Db.Invariant.diff_comm _ (Shape.prod K I) _ _ _ (invariant hw) x y
   have q34 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Db.diff w.q y x)
   have q35 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Db.diff w.q x y)
   let q36 := RankCircuits.Cash.Proof.pre (Db.diff w.q x y) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := @RankCircuits.Cash.Proof.normNeg _ q8 _ _ _ q35 q37
   let q39 := RankCircuits.Cash.Proof.pre (Db.diff w.q y x) (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q40 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q39
   have q41 := @RankCircuits.Cash.Proof.aj ℝ q8 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
   have q42 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ q34 q38 q41
   have q43 := @RankCircuits.Cash.Proof.certify _ q8 RankCircuits.Cash.Proof.Kind.eq _ _ _ q42 q33
   have q44 := @RankCircuits.Cash.Proof.preR _ q8 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q39)
   have q45 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
   have q46 := @RankCircuits.Cash.Proof.preR _ q8 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q36)
   have q47 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
   let q48 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) q39
   let q49 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q48
   let q50 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) q36
   have q51 := @RankCircuits.Cash.Proof.aj ℝ q8 q49 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
   have q52 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q45 q47 q51
   have q53 := @RankCircuits.Cash.Proof.heqMul _ q8 _ _ _ q43 q52
   have q54 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 8⟩) (⟨0, 1, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q48) (@Eq.refl Bool true)
   have q55 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q50) (@Eq.refl Bool true)
   let q56 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q50
   have q57 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 8⟩ q48) q56
   have q58 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q54 q55 q57
   have q59 := @RankCircuits.Cash.Proof.heqMul _ q8 _ _ _ q53 q58
   let q60 := RankCircuits.Cash.Proof.pre (wr x) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := @RankCircuits.Cash.Proof.normNeg _ q8 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 (wr x)) q61
   have q63 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q36) rfl
   have q64 := @RankCircuits.Cash.Proof.normMul _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 2) q35 q63
   let q65 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q36
   let q66 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q60
   have q67 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ q64 q62 (@RankCircuits.Cash.Proof.aj ℝ q8 q65 q66)
   let q68 := RankCircuits.Cash.Proof.pre (wr y) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := @RankCircuits.Cash.Proof.normNeg _ q8 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 (wr y)) q69
   let q71 := RankCircuits.Cash.Proof.node q65 q66
   let q72 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q68
   have q73 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ q67 q70 (@RankCircuits.Cash.Proof.ajs ℝ q8 q71 q72)
   have q74 := @RankCircuits.Cash.Proof.normAdd _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 (we x)) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (we y)) (@RankCircuits.Cash.Proof.ajs ℝ q8 q19 q15)
   have q75 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q14) rfl
   have q76 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q18) rfl
   let q77 := RankCircuits.Cash.Proof.leaf { p := nat_lit 10, n := nat_lit 0, d := nat_lit 0 } q14
   let q78 := RankCircuits.Cash.Proof.leaf { p := nat_lit 10, n := nat_lit 0, d := nat_lit 0 } q18
   have q79 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q75 q76 (@RankCircuits.Cash.Proof.aj ℝ q8 q77 q78)
   have q80 := @RankCircuits.Cash.Proof.normMul _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q8 10) q74 q79
   let q81 := RankCircuits.Cash.Proof.node q78 q71
   have q82 := @RankCircuits.Cash.Proof.right1 _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q71 q78) (@RankCircuits.Cash.Proof.aj ℝ q8 q77 q81)
   have q83 := @RankCircuits.Cash.Proof.aj ℝ q8 q72 (RankCircuits.Cash.Proof.node q77 q81)
   have q84 := @RankCircuits.Cash.Proof.left1 _ q8 _ _ _ _ _ q82 q83
   have q85 := @RankCircuits.Cash.Proof.normAdd _ q8 _ _ _ _ _ q73 q80 q84
   have q86 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q23 rfl
   have q87 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q25 rfl
   have q88 := @RankCircuits.Cash.Proof.preL _ q8 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q36)
   have q89 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q88 rfl
   have q90 := @RankCircuits.Cash.Proof.preL _ q8 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q60)
   have q91 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q90 rfl
   let q92 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q50
   let q93 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) q60
   let q94 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q93
   have q95 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q89 q91 (@RankCircuits.Cash.Proof.aj ℝ q8 q92 q94)
   let q96 := RankCircuits.Cash.Proof.leaf { p := nat_lit 10, n := nat_lit 0, d := nat_lit 0 } q29
   let q97 := RankCircuits.Cash.Proof.node q92 q94
   have q98 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q87 q95 (@RankCircuits.Cash.Proof.ajs ℝ q8 q96 q97)
   let q99 := RankCircuits.Cash.Proof.leaf { p := nat_lit 10, n := nat_lit 0, d := nat_lit 0 } q27
   let q100 := RankCircuits.Cash.Proof.node q97 q96
   have q101 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q86 q98 (@RankCircuits.Cash.Proof.aj ℝ q8 q99 q100)
   have q102 := @RankCircuits.Cash.Proof.preL _ q8 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q68)
   have q103 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 rfl
   let q104 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) q68
   let q105 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q104
   have q106 := @RankCircuits.Cash.Proof.aj ℝ q8 q105 (RankCircuits.Cash.Proof.node q99 q100)
   have q107 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q103 q101 q106
   have q108 := @RankCircuits.Cash.Proof.normMul _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q85 q107
   let q109 := RankCircuits.Cash.Proof.pre q6 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q110 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q109
   let q111 := RankCircuits.Cash.Proof.pre q5 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q112 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q111
   let q113 := RankCircuits.Cash.Proof.node q112 q96
   have q114 := @RankCircuits.Cash.Proof.right1 _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q112 q96) (@RankCircuits.Cash.Proof.aj ℝ q8 q97 q113)
   let q115 := RankCircuits.Cash.Proof.node q97 q113
   have q116 := @RankCircuits.Cash.Proof.right1 _ q8 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.aj ℝ q8 q99 q115)
   let q117 := RankCircuits.Cash.Proof.node q110 q105
   have q118 := @RankCircuits.Cash.Proof.aj ℝ q8 q117 (RankCircuits.Cash.Proof.node q99 q115)
   have q119 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q110 q105) q116 q118
   have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := @RankCircuits.Cash.Proof.normNeg ℝ q8 q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q109) q110 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q120
   have q122 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q121 (@RankCircuits.Cash.Proof.ajs ℝ q8 q112 q110)
   have q123 := @RankCircuits.Cash.Proof.normAdd _ q8 _ _ _ _ _ q122 q108 q119
   have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q27 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q50 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @RankCircuits.Cash.Proof.both ℝ q8 q92 q94 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q125 q126 q9
   have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q29 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q130 := @RankCircuits.Cash.Proof.both ℝ q8 q112 q96 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111) (RankCircuits.Cash.Proof.leaf
     ⟨0, 10, 0⟩ q29) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q128 q129 q9
   have q131 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q127 q130 q9
   have q132 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q124 q131 q9
   have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q135 := @RankCircuits.Cash.Proof.both ℝ q8 q110 q105 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q109) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q104) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q133 q134 q9
   have q136 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q135 q132 q9
   have q137 := @RankCircuits.Cash.Proof.normNeg _ q8 q7 _ _ q123 q136
   let q138 := RankCircuits.Cash.Proof.pre q4 (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := @RankCircuits.Cash.Proof.normNeg _ q8 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q139
   let q141 := RankCircuits.Cash.Proof.pre q3 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q142 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q141
   let q143 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q138
   have q144 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q140 (@RankCircuits.Cash.Proof.ajs ℝ q8 q142 q143)
   let q145 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q109) (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q104)
   let q146 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 10, d := nat_lit 0 } q27
   let q147 := RankCircuits.Cash.Proof.node q146 q142
   let q148 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q50)
     (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q93)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q111)
     (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 10, d := nat_lit 0 } q29))
   have q149 := @RankCircuits.Cash.Proof.right0 _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q142 q146) (@RankCircuits.Cash.Proof.aj ℝ q8 q147 q148)
   have q150 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q143 q145) (RankCircuits.Cash.Proof.node q147 q148)
   have q151 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q143 q145) q149 q150
   have q152 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ q144 q137 q151
   have q154 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 8⟩) rfl
   have q155 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q138) (@Eq.refl Bool true)
   have q156 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q109) (@Eq.refl Bool true)
   have q157 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q104) (@Eq.refl Bool true)
   let q158 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q109
   let q159 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q104
   have q160 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q156 q157 (@RankCircuits.Cash.Proof.aj ℝ q8 q158 q159)
   let q161 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 8 } q138
   let q162 := RankCircuits.Cash.Proof.node q158 q159
   have q163 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q155 q160 (@RankCircuits.Cash.Proof.aj ℝ q8 q161 q162)
   have q164 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 8⟩) (⟨0, 2, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q50) rfl
   have q165 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q93) (@Eq.refl Bool true)
   let q166 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 8 } q50
   let q167 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q93
   have q168 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q164 q165 (@RankCircuits.Cash.Proof.aj ℝ q8 q166 q167)
   have q169 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q111) (@Eq.refl Bool true)
   have q170 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 8⟩) (⟨0, 10, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q29) (@Eq.refl Bool true)
   let q171 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 8 } q111
   let q172 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 10, d := nat_lit 8 } q29
   have q173 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q169 q170 (@RankCircuits.Cash.Proof.aj ℝ q8 q171 q172)
   let q174 := RankCircuits.Cash.Proof.node q166 q167
   let q175 := RankCircuits.Cash.Proof.node q171 q172
   have q176 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q168 q173 (@RankCircuits.Cash.Proof.aj ℝ q8 q174 q175)
   have q177 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 8⟩) (⟨0, 10, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q27) (@Eq.refl Bool true)
   have q178 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q141) (@Eq.refl Bool true)
   let q179 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 10, d := nat_lit 8 } q27
   let q180 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q141
   have q181 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q177 q178 (@RankCircuits.Cash.Proof.aj ℝ q8 q179 q180)
   let q182 := RankCircuits.Cash.Proof.node q179 q180
   let q183 := RankCircuits.Cash.Proof.node q174 q175
   have q184 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q181 q176 (@RankCircuits.Cash.Proof.aj ℝ q8 q182 q183)
   let q185 := RankCircuits.Cash.Proof.node q161 q162
   have q186 := @RankCircuits.Cash.Proof.aj ℝ q8 q185 (RankCircuits.Cash.Proof.node q182 q183)
   have q187 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q163 q184 q186
   have q189 := @RankCircuits.Cash.Proof.preL _ q8 q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q39)
   have q190 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q189 rfl
   have q191 := @RankCircuits.Cash.Proof.mulR ℝ q8 q19 q66 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) q30 q94 (RankCircuits.Cash.Proof.node q94 q30) q26 q91
     (@RankCircuits.Cash.Proof.ajs ℝ q8 q30 q94)
   have q192 := @RankCircuits.Cash.Proof.aj ℝ q8 q49 (RankCircuits.Cash.Proof.node q94 q30)
   have q193 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q190 q191 q192
   have q194 := @RankCircuits.Cash.Proof.normSub ℝ q8 (Db.diff w.q y x) (wr x) q40 q66 (RankCircuits.Cash.Proof.node q40 q66) q34 q62 (@RankCircuits.Cash.Proof.aj ℝ q8 q40 q66)
   have q195 := @RankCircuits.Cash.Proof.aj ℝ q8 q40 (RankCircuits.Cash.Proof.node q19 q66)
   have q196 := @RankCircuits.Cash.Proof.left1 _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q66 q19) q195
   have q197 := @RankCircuits.Cash.Proof.normAdd _ q8 _ _ _ _ _ q194 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (we x)) q196
   have q198 := @RankCircuits.Cash.Proof.normMul _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q197 q193
   let q199 := RankCircuits.Cash.Proof.node q112 q30
   have q200 := @RankCircuits.Cash.Proof.right1 _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q112 q30) (@RankCircuits.Cash.Proof.aj ℝ q8 q94 q199)
   let q201 := RankCircuits.Cash.Proof.node q94 q199
   have q202 := @RankCircuits.Cash.Proof.right1 _ q8 _ _ _ _ _ q200 (@RankCircuits.Cash.Proof.aj ℝ q8 q49 q201)
   have q203 := @RankCircuits.Cash.Proof.normAdd _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q198 q202
   have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q205 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q141
   have q206 := @RankCircuits.Cash.Proof.normNeg ℝ q8 q3 q142 q205 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q204
   have q207 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q49 q205) q201
   have q208 := @RankCircuits.Cash.Proof.left0 _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q49 q205) q207
   have q209 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ q203 q206 q208
   have q210 := @RankCircuits.Cash.Proof.certify _ q8 RankCircuits.Cash.Proof.Kind.ge _ _ _ q209 (proj_exchange hw _ _ (Has.swap h) none b)
   have q211 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q48) rfl
   have q212 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q141) rfl
   let q213 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q48
   let q214 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 8 } q141
   have q215 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q211 q212 (@RankCircuits.Cash.Proof.aj ℝ q8 q213 q214)
   have q216 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q93) rfl
   have q217 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q111) rfl
   have q218 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q29) rfl
   let q219 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q111
   let q220 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q29
   have q221 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q217 q218 (@RankCircuits.Cash.Proof.aj ℝ q8 q219 q220)
   let q222 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 8 } q93
   let q223 := RankCircuits.Cash.Proof.node q219 q220
   have q224 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q216 q221 (@RankCircuits.Cash.Proof.aj ℝ q8 q222 q223)
   have q225 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q213 q214) (RankCircuits.Cash.Proof.node q222 q223)
   have q226 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q215 q224 q225
   have q227 := @RankCircuits.Cash.Proof.hmul _ q8 _ _ _ _ _ q210 q154 q226
   have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q141 (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
   have q229 := @RankCircuits.Cash.Proof.right1 ℝ q8 q213 q214 q180 RankCircuits.Cash.Proof.z q213 q228 (@RankCircuits.Cash.Proof.azr ℝ q8 q213)
   let q230 := RankCircuits.Cash.Proof.node q179 q213
   have q231 := @RankCircuits.Cash.Proof.left1 ℝ q8 q179 q180 (RankCircuits.Cash.Proof.node q213 q214) q213 q230 q229 (@RankCircuits.Cash.Proof.aj ℝ q8 q179 q213)
   have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q93 (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
   have q233 := @RankCircuits.Cash.Proof.left1 ℝ q8 q166 q167 q222 RankCircuits.Cash.Proof.z q166 q232 (@RankCircuits.Cash.Proof.azr ℝ q8 q166)
   have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q111 (⟨0, 1, 8⟩) (⟨1, 0, 8⟩) rfl
   have q235 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q29 (⟨0, 10, 8⟩) (⟨1, 0, 8⟩) (⟨0, 1, 0⟩) rfl
   let q236 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q29
   have q237 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q234 q235 (@RankCircuits.Cash.Proof.azl ℝ q8 q236)
   have q238 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q233 q237 (@RankCircuits.Cash.Proof.aj ℝ q8 q166 q236)
   let q239 := RankCircuits.Cash.Proof.node q166 q236
   have q240 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q231 q238 (@RankCircuits.Cash.Proof.aj ℝ q8 q230 q239)
   have q241 := @RankCircuits.Cash.Proof.aj ℝ q8 q185 (RankCircuits.Cash.Proof.node q230 q239)
   have q242 := @RankCircuits.Cash.Proof.left1 _ q8 _ _ _ _ _ q240 q241
   let q244 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q36
   have q245 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ q35 q70 (@RankCircuits.Cash.Proof.ajs ℝ q8 q244 q72)
   have q246 := @RankCircuits.Cash.Proof.aj ℝ q8 q72 (RankCircuits.Cash.Proof.node q15 q244)
   have q247 := @RankCircuits.Cash.Proof.left1 _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q244 q15) q246
   have q248 := @RankCircuits.Cash.Proof.normAdd _ q8 _ _ _ _ _ q245 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (we y)) q247
   have q249 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
   let q250 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q50
   have q251 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q24 q249 (@RankCircuits.Cash.Proof.aj ℝ q8 q28 q250)
   let q252 := RankCircuits.Cash.Proof.node q28 q250
   have q253 := @RankCircuits.Cash.Proof.mulR _ q8 _ _ _ _ _ _ q103 q251 (@RankCircuits.Cash.Proof.aj ℝ q8 q105 q252)
   have q254 := @RankCircuits.Cash.Proof.normMul _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q248 q253
   let q255 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q138
   have q256 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q255 q105) q252
   have q257 := @RankCircuits.Cash.Proof.right0 _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q255 q105) q256
   have q258 := @RankCircuits.Cash.Proof.normAdd _ q8 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q254 q257
   have q259 := @RankCircuits.Cash.Proof.left1 ℝ q8 q255 q105 q110 q117 (RankCircuits.Cash.Proof.node q255 q117) (@RankCircuits.Cash.Proof.ajs ℝ q8 q105 q110) (@RankCircuits.Cash.Proof.aj ℝ q8 q255 q117)
   have q260 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q255 q117) q252
   have q261 := @RankCircuits.Cash.Proof.left0 _ q8 _ _ _ _ _ q259 q260
   have q262 := @RankCircuits.Cash.Proof.normSub _ q8 _ _ _ _ _ q258 q121 q261
   have q263 := @RankCircuits.Cash.Proof.certify _ q8 RankCircuits.Cash.Proof.Kind.ge _ _ _ q262 (proj_exchange hw _ _ h (some v) b)
   have q264 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q138) rfl
   have q265 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q109) rfl
   have q266 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q104) rfl
   let q267 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 8 } q109
   let q268 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 8 } q104
   have q269 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q265 q266 (@RankCircuits.Cash.Proof.aj ℝ q8 q267 q268)
   let q270 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q138
   let q271 := RankCircuits.Cash.Proof.node q267 q268
   have q272 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q264 q269 (@RankCircuits.Cash.Proof.aj ℝ q8 q270 q271)
   have q273 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q27) rfl
   have q274 := @RankCircuits.Cash.Proof.mLeaf _ q8 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8⟩) (⟨1, 0, 8⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q50) rfl
   let q275 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 8 } q27
   have q276 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q273 q274 (@RankCircuits.Cash.Proof.aj ℝ q8 q275 q56)
   have q277 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q270 q271) (RankCircuits.Cash.Proof.node q275 q56)
   have q278 := @RankCircuits.Cash.Proof.mulL _ q8 _ _ _ _ _ _ q272 q276 q277
   have q279 := @RankCircuits.Cash.Proof.hmul _ q8 _ _ _ _ _ q263 q154 q278
   have q280 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q138 (⟨0, 1, 8⟩) (⟨1, 0, 8⟩) rfl
   have q281 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q109 (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
   have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q104 (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
   have q283 := @RankCircuits.Cash.Proof.both ℝ q8 q158 q159 q267 q268 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q281 q282 q9
   have q284 := @RankCircuits.Cash.Proof.both ℝ q8 q161 q162 q270 q271 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q280 q283 q9
   have q285 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q27 (⟨0, 10, 8⟩) (⟨1, 0, 8⟩) (⟨0, 1, 0⟩) rfl
   let q286 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q27
   have q287 := @RankCircuits.Cash.Proof.left0 _ q8 _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.aj ℝ q8 q286 q213)
   have q288 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q50 (⟨0, 2, 8⟩) (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
   let q289 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 8 } q50
   have q290 := @RankCircuits.Cash.Proof.left0 _ q8 _ _ _ _ _ q288 (@RankCircuits.Cash.Proof.aj ℝ q8 q289 q236)
   let q291 := RankCircuits.Cash.Proof.node q286 q213
   let q292 := RankCircuits.Cash.Proof.node q289 q236
   have q293 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q287 q290 (@RankCircuits.Cash.Proof.aj ℝ q8 q291 q292)
   have q294 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.node q291 q292)
   have q295 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q284 q293 q294
   have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q50 (⟨1, 0, 8⟩) (⟨0, 1, 8⟩) rfl
   have q298 := @RankCircuits.Cash.Proof.right0 ℝ q8 q289 q236 q56 RankCircuits.Cash.Proof.z q236 q297 (@RankCircuits.Cash.Proof.azl ℝ q8 q236)
   have q299 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q48 (⟨0, 1, 8⟩) (⟨1, 0, 8⟩) rfl
   have q300 := @RankCircuits.Cash.Proof.right1 ℝ q8 q286 q213 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 8⟩ q48) RankCircuits.Cash.Proof.z q286 q299 (@RankCircuits.Cash.Proof.azr ℝ q8 q286)
   have q301 := @RankCircuits.Cash.Proof.both _ q8 _ _ _ _ _ _ _ q300 q298 (@RankCircuits.Cash.Proof.aj ℝ q8 q286 q236)
   have q303 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q304 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q305 := @RankCircuits.Cash.Proof.both ℝ q8 q28 q30 q286 q236 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q303 q304 q9
   have q307 := fun (q1 : ¬q3 - q4 ≤ q7) => have q153 := (@RankCircuits.Cash.Proof.certify _ q8 RankCircuits.Cash.Proof.Kind.gt _ _ _ q152 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q7 q1) :);
     have q188 := (@RankCircuits.Cash.Proof.hmul _ q8 _ _ _ _ _ q153 q154 q187 :); have q243 := (@RankCircuits.Cash.Proof.hadd _ q8 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q188 q227 q242 :);
     have q296 := (@RankCircuits.Cash.Proof.hadd _ q8 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q243 q279 q295 :);
     have q302 := (@RankCircuits.Cash.Proof.hadd _ q8 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q59 q296 q301 :); have q306 := (@RankCircuits.Cash.Proof.hadd ℝ q8 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt
     (RankCircuits.Cash.Proof.node q28 q30) (RankCircuits.Cash.Proof.node q286 q236) RankCircuits.Cash.Proof.z q32 q302 q305 :); (@RankCircuits.Cash.Proof.hfalse _ q8 q306 :)
   exact Classical.byContradiction q307)

end Sound
end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
