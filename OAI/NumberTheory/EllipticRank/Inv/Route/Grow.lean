-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Route.Deficit
public import OAI.NumberTheory.EllipticRank.Inv.Route.Route

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

variable (r)

/-- Seed capital for a job pool. -/
def seed (fast : Bool) := stride P • r.unload fast

/-- Excess fast reserve due to discount. -/
def gain := P.s.T^12 • r.unload true

/-- One unit's injections from deficit. -/
def injection := P.s.T^12 • r.deficit

/-- One unit's dues for redemptions. -/
def due := stride P • r.lots

theorem gain_full : P.s.l • r.gain = r.seed true := by
  rw [gain,seed,← mul_smul,mul_comm]

/-- Slow and fast seeds plus injection can fund unit demand with fast gain to spare. -/
theorem liquid :
    r.gain + stride P • r.demand ≤ r.seed false + (r.injection + r.seed true) := by
  have h : r.unload true + P.s.l • r.demand ≤
      P.s.l • r.unload false + (r.deficit + P.s.l • r.unload true) := by
    refine (add_le_add le_rfl r.covered).trans ?_
    have e : (P.s.l-1) • r.unload true + r.unload true = P.s.l • r.unload true := by
      rw [← succ_nsmul,Nat.sub_add_cancel (show 1 ≤ P.s.l by (set_option backward.isDefEq.respectTransparency false in
                                                              have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                              have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                                              have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                              have q5 := Grains.Proof.pre_pos _ 1 _ q4 Grains.Proof.eps_pos
                                                              let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                              have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast P.s.l)
                                                              have q8 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q7 (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                              have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q11 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                                              have q12 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q9 q10 q11
                                                              have q13 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast P.s.l) RankCircuits.Cash.Proof.eps) _ _ q8 q12
                                                              have q14 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps))
                                                              have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1) q13 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q9 q14)
                                                              have q17 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps)
                                                              have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                              have q20 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                              have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q23 := fun (q1 : ¬1 ≤ P.s.l) => have q16 := (@RankCircuits.Cash.Proof.sendGap ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) P.s.l 1 rfl
                                                                (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q19 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q5 rfl)
                                                                (RankCircuits.Cash.Proof.certify _ _ _ _ q15 q16) q18 :); have q22 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q19 q20 q21 :); (RankCircuits.Cash.Proof.hfalse q22 :)
                                                              exact Classical.byContradiction q23))]
    rw [out,← e]
    exact le_of_eq (by ac_rfl)
  unfold gain seed injection stride
  simpa only [smul_add,mul_smul] using nsmul_le_nsmul_right h (P.s.T^12)

/-- Do one slow step. Besides reserving fast inputs and dues and gain,
this returns the slow seed. -/
theorem line :
    r.Can (r.seed false + (r.injection + r.seed true))
      (r.seed false + ((r.due + r.gain) + stride P • r.load true))
      1 0 0 := by
  rw [add_comm (r.seed false) ((r.due + r.gain) + _)]

  refine (Can.slow _).up (le_trans ?_ r.liquid)
  rw [due,demand,smul_add,smul_add]
  exact le_of_eq (by ac_rfl)

/-- Do q slow steps reusing slow seed, then one fast batch.
Returns both seed capitals plus dues and gain. -/
theorem period {q : ℕ} (hq : 0 < q) :
    r.Can ((r.seed false + q • r.seed true) + q • r.injection)
      ((r.seed false + q • r.seed true) + q • (r.due + r.gain))
      q q 1 := by
  have p := r.line.repeat_catalyst q
  rw [mul_one,mul_zero,smul_add q (r.due + r.gain),
    ← add_assoc (r.seed false) (q • (r.due + r.gain))] at p
  have p := p.trans (Can.fast hq _)
  rw [add_zero,zero_add,zero_add,smul_add q r.injection] at p
  exact (p.up (le_of_eq (by ac_rfl))).down
    (le_of_eq (by unfold seed; ac_rfl))

/-- Repeat period ℓ times: gains double fast seed capital. -/
theorem doubling {q : ℕ} (hq : 0 < q) :
    r.Can ((r.seed false + q • r.seed true) + (P.s.l*q) • r.injection)
      ((r.seed false + (q*2) • r.seed true) + (P.s.l*q) • r.due)
      (P.s.l*q) (P.s.l*q) P.s.l := by
  have p := (r.period hq).repeat_catalyst P.s.l
  rw [mul_one,← mul_smul,← mul_smul,smul_add,
    show (P.s.l*q) • r.gain = q • r.seed true by rw [mul_comm,mul_smul,r.gain_full]] at p
  refine p.down (le_of_eq ?_)
  rw [mul_two,add_smul]
  rw [← add_assoc (r.seed false) (q • r.seed true),add_assoc,
      add_comm (q • r.seed true) ((P.s.l*q) • r.due)]

/-- Initial cargo: seeds only once, plus injections for all units. -/
def start (u : ℕ) := r.seed false + r.seed true + u • r.injection

/-- Iterate doubling: exponentially many units with only nℓ fast batches. -/
theorem stages (n : ℕ) :
    ∃ u : ℕ, u + P.s.l = P.s.l * 2^n ∧
    r.Can (r.start u)
      ((r.seed false + (2^n : ℕ) • r.seed true) + u • r.due)
      u u (n * P.s.l) := by
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    rw [start,zero_smul,zero_smul,pow_zero,one_smul,zero_mul]
    exact Can.nil
  | succ n ih =>
    obtain ⟨u,e,p⟩ := ih
    rw [pow_succ,Nat.succ_mul]
    refine ⟨u + P.s.l*2^n, by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := P.s.l
                               let q3 := 2 ^ n
                               let q4 := q2 * q3
                               let q5 := u + q4 + q2
                               let q6 := q2 * (q3 * 2)
                               let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q9 := @RankCircuits.Cash.Rules.castNatMul ℝ q8 q2 (q3 * 2)
                               let q10 : ℝ := Nat.cast q2
                               have q11 := @RankCircuits.Cash.Proof.epsR ℝ q8 ((RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps : ℝ) :)
                               have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q11 rfl
                               have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatPow ℝ _ _ n) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.normNat ℝ q8 2) q12
                               have q14 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q8 q3 2) q13
                               have q15 := @RankCircuits.Cash.Proof.epsL ℝ q8 ((RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps : ℝ) :)
                               have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q10 _ _ _ 1 q15) rfl
                               have q17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10) q14 q16
                               have q18 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Nat.cast u)
                               have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q8 ((Nat.cast 2 ^ n : ℝ) :)
                               have q20 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q8 2 n) q19
                               have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q10 _ _ _ 1 q15) rfl
                               have q22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10) q20 q21
                               have q23 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q8 q2 q3) q22
                               have q24 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q18 q23 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q25 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q8 u q4) q24
                               have q26 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               have q27 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ q2) q26
                               have q28 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q27 (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               have q29 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
                               have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q32 q29
                               have q34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q30 q33 q29
                               let q35 := RankCircuits.Cash.Proof.pre q10 1 (RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps)
                               have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q36 q29
                               have q38 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) _ _ q28 q37
                               have q39 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q35 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q40 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                 ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps))))
                                 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                               have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q9 q17) q38 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q39 q40)
                               have q43 := fun (q7 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q5 q6) => have q42 := (@RankCircuits.Cash.Proof.sendGap ℝ q8 ℕ (RankCircuits.Cash.embeddingNat ℝ) q5 q6 rfl q7 :);
                                 (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42 :)
                               have q45 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q9 q17) (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                               have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q35 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                               have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q30 q46 q29
                               have q48 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q6) RankCircuits.Cash.Proof.eps) _ _ q45 q47
                               have q49 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q35 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q50 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q51 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                 ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps))))
                                 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                               have q52 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q50 q49 q51
                               have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q27 q48 q52
                               have q55 := fun (q44 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q6 q5) => have q54 := (@RankCircuits.Cash.Proof.sendGap ℝ q8 ℕ (RankCircuits.Cash.embeddingNat ℝ) q6 q5 rfl q44 :);
                                 (RankCircuits.Cash.Proof.certify _ _ _ _ q53 q54 :)
                               have q58 := RankCircuits.Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ u q2) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ q10 _ _ _ q18
                                 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) q33
                               have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatMul ℝ q8 q2 q3) q22) q58 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                               have q60 := @RankCircuits.Cash.Proof.sendCmp ℝ q8 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.eq (u + q2) q4 e
                               have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q35) rfl
                               have q62 := @RankCircuits.Cash.Proof.epsR ℝ q8 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                               have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                               have q64 := @RankCircuits.Cash.Proof.epsR ℝ q8 (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps)
                               have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                               have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q65 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q67 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                               have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q61 q67
                               have q69 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q59 q60) q68
                               have q70 := @RankCircuits.Cash.Proof.azr ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q73 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q71 q72 q29
                               have q74 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q73 q70) q36 q70
                               have q76 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                               have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q79 := fun (q57 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                 ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35))) =>
                                 have q75 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q57 q69 q74 :); have q78 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q75 q76 q77 :); (RankCircuits.Cash.Proof.hfalse q78 :)
                               have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q35) rfl
                               have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q62 rfl
                               have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q64 rfl
                               have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q82 q83 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q85 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                               have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q81 q85
                               have q89 := fun (q80 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                 ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                                 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35))) =>
                                 have q87 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q80 (RankCircuits.Cash.Proof.heqMul _ _ _ q69 q86) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q33 q70)
                                 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q35 _ _ rfl) q70) :); have q88 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q87 q76 q77 :); (RankCircuits.Cash.Proof.hfalse q88 :)
                               have q90 := fun (q1 : ¬q5 = q6) => have q56 := (Or.imp q43 q55 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q56 q79 q89 :)
                               exact Classical.byContradiction q90),?_⟩
    have up := p.carry ((P.s.l * 2^n) • r.injection)
    have dq := (r.doubling (q := 2^n) (by positivity)).carry (u • r.due)
    rw [start,add_smul,add_smul]
    refine (up.up ?_).trans ((dq.up ?_).down ?_)
    all_goals apply le_of_eq; try unfold start
    all_goals simp only [add_comm,add_left_comm,add_assoc]

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
