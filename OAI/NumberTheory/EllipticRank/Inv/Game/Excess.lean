-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Convex
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
public import OAI.NumberTheory.EllipticRank.Inv.API.Clamp
public import OAI.NumberTheory.EllipticRank.Inv.Game.Play
public import OAI.NumberTheory.EllipticRank.Inv.API.Sums

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

/-- Pool error over places. -/
theorem weighted_bound {f : P.K.V → ℝ} {r : ℝ} (nn : 0 ≤ r) (h : ∀ v, |f v| ≤ r) :
    |∑ v, P.K.wt v * f v| ≤ P.s.l * r := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right P.wt_le nn))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun v _ => ?_)
  rw [abs_mul,abs_of_nonneg (P.wt_nn _)]
  exact mul_le_mul_of_nonneg_left (h v) (P.wt_nn v)

namespace Blanket

variable {p : P.Table} (hp : P.Blanket p)
include hp

theorem ent (c : Ctx P.C.tokens.Sym) {X : Type} (f : c.Ω → X) :
    |p.ent c f| ≤ (P.s.M : ℝ)^20 :=
  (hp.bound none _ zero_le_one (c.clamp_tap 1 f zero_le_one le_rfl)).trans_eq (one_mul _)

theorem rkey (t : P.C.Tok) :
    |p.rkey t| ≤ (P.s.M : ℝ)^20 := hp.ent _ _

theorem rate {l} (h : P.GoodLot l) :
    |l.total p.rkey| ≤ (P.s.M : ℝ)^21 :=
  (abs_total_bound (fun _ => hp.rkey _)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : ℝ := Nat.cast P.s.M
                                                    have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                    have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                    have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                    have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                    have q10 := Grains.Proof.pre_pos _ 20 _ q9 Grains.Proof.eps_pos
                                                    let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast (SlotList.size l))
                                                    have q13 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                                    have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q13) rfl
                                                    have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q14
                                                    have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q13) rfl
                                                    have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q13) rfl
                                                    have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q18
                                                    have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q13) rfl
                                                    have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                                    have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q13) rfl
                                                    have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                                    have q24 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps)
                                                    have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 20 q24) rfl
                                                    have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q12 q23 q25
                                                    have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q2 21 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 20 _ _ _ q23 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2)
                                                      (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 20 1 q13) rfl)) q27
                                                    have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 q28 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                    have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 1 q13) rfl
                                                    have q32 := @RankCircuits.Cash.Proof.epsL ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps)
                                                    have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 20 q32) rfl
                                                    have q34 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 (RankCircuits.Cash.Proof.pre (Nat.cast
                                                      (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 21 RankCircuits.Cash.Proof.eps))
                                                    have q35 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q33 q31 q34
                                                    have q37 := @RankCircuits.Cash.Proof.sendCmp ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size l) P.s.M (And.left h)
                                                    have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q39 := @RankCircuits.Cash.Proof.ajs ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                      ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps))
                                                    have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q38) q39
                                                    have q42 := fun (q1 : (¬Nat.cast (SlotList.size l) * q2 ^ 20 ≤ q2 ^ 21 :)) => have q30 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q29
                                                      (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q36 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) q30 q35 :);
                                                      have q41 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q36 (RankCircuits.Cash.Proof.certify _ _ _ _ q40 q37) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q38
                                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q41 :)
                                                    exact Classical.byContradiction q42))

theorem diff {α} (x y : Bundle P.C.tokens α) :
    |p.diff x y| ≤ (P.s.M : ℝ)^20 := hp.ent _ _

theorem ask (d : Coupon P.C P.roll) (x : Bundle P.C.tokens d.src) :
    |d.ask P.C.offer p x| ≤ (P.s.M : ℝ)^20 := by
  unfold Coupon.ask; exact abs_expect_bound (fun _ => hp.ent _ _)

theorem rebate {K I : Shape P.g} (x : Bundle P.C.tokens (K.prod I)) :
    |p.rebate P.s.B x| ≤ (P.s.M : ℝ)^24 := by
  unfold Db.rebate
  refine (weighted_bound (r := (P.s.M : ℝ)^22) (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : ℝ := Nat.cast P.s.M
                                                    have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                    have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                    have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                    have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                    have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                    have q10 := Grains.Proof.pre_pos _ 22 _ q9 Grains.Proof.eps_pos
                                                    let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q12 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                                    have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q12) rfl
                                                    have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q13
                                                    have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q12) rfl
                                                    have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                                    have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q12) rfl
                                                    have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q17
                                                    have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q12) rfl
                                                    have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                    have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 1 q12) rfl
                                                    have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q21
                                                    have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 11 11 q12) rfl
                                                    have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                    have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q2 22 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q11) (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q25) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                    have q28 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q2 22 RankCircuits.Cash.Proof.eps)
                                                    have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
                                                    have q31 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                    have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q34 := fun (q1 : (¬0 ≤ q2 ^ 22 :)) => have q27 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                      have q30 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) q27 q29 :); have q33 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q30 q31 q32 :);
                                                      (RankCircuits.Cash.Proof.hfalse q33 :)
                                                    exact Classical.byContradiction q34)) ?_).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         let q2 : ℝ := Nat.cast P.s.M
                                                                                                         have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                                         have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                                                                         have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                           (Scale.grain P.s))))
                                                                                                         have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                           (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                         have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                           (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                         have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                           (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                                                         have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                                                                         have q10 := Grains.Proof.pre_pos _ 22 _ q9 Grains.Proof.eps_pos
                                                                                                         let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                         have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q11 (Nat.cast P.s.l)
                                                                                                         have q13 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                                                                                         have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q13) rfl
                                                                                                         have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _
                                                                                                           (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q14
                                                                                                         have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q13) rfl
                                                                                                         have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                                                                                         have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q13) rfl
                                                                                                         have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q18
                                                                                                         have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q13) rfl
                                                                                                         have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                                                                                         have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                           (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 1 q13) rfl
                                                                                                         have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q22
                                                                                                         have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                           (RankCircuits.Cash.Proof.preB q2 _ _ _ 11 11 q13) rfl
                                                                                                         have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                                                                                         have q26 := @RankCircuits.Cash.Proof.epsL ℝ q11 (RankCircuits.Cash.Proof.pre q2 22 RankCircuits.Cash.Proof.eps)
                                                                                                         have q27 := RankCircuits.Cash.Proof.preL (Nat.cast P.s.l) _ _ _ 1 q26
                                                                                                         have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                                                                         have q29 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q12 q25 q28
                                                                                                         have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q13) rfl
                                                                                                         have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 2 _ _ _ q15
                                                                                                           (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                                                           (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 1 q13) rfl)) q30
                                                                                                         have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q13) rfl
                                                                                                         have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                                                                                                         have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                           (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q13) rfl
                                                                                                         have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
                                                                                                         have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                                           (⟨0, 1, 0⟩) rfl
                                                                                                         have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q29 (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q36)
                                                                                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                         have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩)
                                                                                                           (RankCircuits.Cash.Proof.preB q2 _ _ _ 22 2 q13) rfl
                                                                                                         have q40 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q2 22 RankCircuits.Cash.Proof.eps)
                                                                                                         have q41 := RankCircuits.Cash.Proof.preR (Nat.cast P.s.l) _ _ _ 1 q40
                                                                                                         have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                                                                                         have q43 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1
                                                                                                           (RankCircuits.Cash.Proof.pre q2 22 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                                           (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps))
                                                                                                         have q44 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q42 q39 q43
                                                                                                         have q46 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 2 _ 2 _ _
                                                                                                           (Grains.Proof.nil q2) rfl
                                                                                                         let q47 := RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps
                                                                                                         have q48 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 128 RankCircuits.Cash.Proof.eps q47 q46 rfl
                                                                                                         have q49 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                           (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 4096 RankCircuits.Cash.Proof.eps q47 q48 rfl
                                                                                                         have q50 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                           (Scale.grain P.s)))) 1 0 _ 131071 RankCircuits.Cash.Proof.eps q47 q49 rfl
                                                                                                         let q51 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps
                                                                                                         have q52 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 131071 q51 q47 q50 rfl
                                                                                                         have q53 := Grains.Proof.repay 1000000 131071 13 q51 q47 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q51) (RankCircuits.Cash.Proof.leaf
                                                                                                           ⟨1, 0, 0⟩ q47)) (Grains.Proof.b_one 1000000 rfl) q52 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                         have q54 := @RankCircuits.Cash.Proof.hpos ℝ q11
                                                                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                                         have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _
                                                                                                           (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩)
                                                                                                           (@RankCircuits.Cash.Proof.epsR ℝ q11 q51) rfl
                                                                                                         have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩)
                                                                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                           (@RankCircuits.Cash.Proof.epsR ℝ q11 q47) rfl
                                                                                                         have q57 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (RankCircuits.Cash.Proof.leaf
                                                                                                           ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q47)
                                                                                                         have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57
                                                                                                         have q59 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q53 q54 q58
                                                                                                         have q60 := Grains.Proof.pre_pos _ 2 _ q9 Grains.Proof.eps_pos
                                                                                                         have q61 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q60 rfl
                                                                                                         have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q47
                                                                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                           (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                           (⟨1, 0, 0⟩) rfl
                                                                                                         have q63 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
                                                                                                         have q64 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q59 q61
                                                                                                           (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q62 q63)
                                                                                                         have q66 := fun (q1 : (¬Nat.cast P.s.l * q2 ^ 22 ≤ q2 ^ 24 :)) =>
                                                                                                           have q38 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q37
                                                                                                           (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q45 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos
                                                                                                           (⟨1, 0, 0⟩) _ q10 rfl) q38 q44 :); have q65 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q64
                                                                                                           (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q51 _ _ rfl)
                                                                                                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q47 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q65 :)
                                                                                                         exact Classical.byContradiction q66))
  intro v
  have h v := hp.bound v _ (d := P.s.M) (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                             have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                             have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                             have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q7 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                             have q8 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q5 q6) (Grains.Proof.head _ _ _ _ q7)
                                             have q9 := Grains.Proof.pre_pos _ 1 _ q8 Grains.Proof.eps_pos
                                             let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q10 (Nat.cast P.s.M)
                                             have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q13 := @RankCircuits.Cash.Proof.azl ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps))
                                             have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q10) (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q12) q13
                                             have q16 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps)
                                             have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                                             have q19 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                             have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q22 := fun (q1 : @Not (@LE.le ℝ _ 0 (Nat.cast P.s.M))) => have q15 := (@RankCircuits.Cash.Proof.certify _ q10 RankCircuits.Cash.Proof.Kind.gt _ _ _ q14
                                               (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q18 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl) q15 q17 :);
                                               have q21 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q18 q19 q20 :); (RankCircuits.Cash.Proof.hfalse q21 :)
                                             exact Classical.byContradiction q22))
    (x.clamp_proj 0 P.s.B (by (set_option backward.isDefEq.respectTransparency false in
                               let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|0|)) q4
                               have q6 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps))
                               have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q5 q6
                               have q9 := fun (q2 : @Eq ℝ (|0|) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q7 q2
                               have q12 := fun (q10 : @Eq ℝ (|0|) (-0)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                 (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q5 q6) q10
                               have q13 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 0)
                               have q15 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                               have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q15
                               have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                               have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                               have q19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                               have q20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                               have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q20)
                               have q22 := Grains.Proof.pre_pos _ 1 _ q21 Grains.Proof.eps_pos
                               have q23 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast P.s.M)
                               have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q25 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps))
                               have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|0|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q23 q24) q25
                               have q28 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps)
                               have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
                               have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                               have q33 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps)
                               have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
                               have q36 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                               have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q41 := fun (q1 : @Not (@LE.le ℝ _ (|0|) (Nat.cast P.s.M))) => have q27 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                 have q39 := (fun (q14 : @RankCircuits.Cash.Proof.Holds ℝ _ RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps))) =>
                                 have q31 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q14 q30) q29 :); have q32 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q27 q31
                                 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q35 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                 (⟨1, 0, 0⟩) _ q22 rfl) q32 q34 :); have q38 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q35 q36 q37 :); (RankCircuits.Cash.Proof.hfalse q38 :) :);
                                 (Or.elim (Or.imp q9 q12 (And.right (And.right q13))) q39 q39 :)
                               exact Classical.byContradiction q41)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.M)
                                                                          let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps
                                                                          have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q6 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps))
                                                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                          have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 P.s.B) (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q5) q6
                                                                          have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.l)
                                                                          have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 P.s.B) q10
                                                                          let q12 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 RankCircuits.Cash.Proof.eps
                                                                          have q13 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                            (RankCircuits.Cash.Proof.pre P.s.B 1 RankCircuits.Cash.Proof.eps))
                                                                          have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 q11 q13
                                                                          have q15 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q14 (Scale.B_le P.s)
                                                                          have q17 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                          have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q17
                                                                          have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                          have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))))
                                                                          have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast P.s.M)) rfl
                                                                          have q24 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 64 RankCircuits.Cash.Proof.eps q4 q23 rfl
                                                                          have q25 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q4 q24 rfl
                                                                          have q26 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                            (Scale.grain P.s)))) 1 0 _ 65535 RankCircuits.Cash.Proof.eps q4 q25 rfl
                                                                          have q27 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                            (@Scale.grain _))) 0 0 _ 65535 q12 q4 q26 rfl
                                                                          have q28 := Grains.Proof.repay 1000000 65535 13 q12 q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                            ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4))
                                                                            (Grains.Proof.b_one 1000000 rfl) q27 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                          have q29 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                          have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q12) rfl
                                                                          have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q4) rfl
                                                                          have q32 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (RankCircuits.Cash.Proof.leaf
                                                                            ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q4)
                                                                          have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q32
                                                                          have q34 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q29 q33
                                                                          have q35 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
                                                                          have q36 := Grains.Proof.pre_pos _ 1 _ q35 Grains.Proof.eps_pos
                                                                          have q37 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q36 rfl
                                                                          have q38 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                            (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                            (⟨1, 0, 0⟩) rfl
                                                                          have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                          have q40 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q34 q37 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q38 q39)
                                                                          have q42 := fun (q1 : ¬P.s.B ≤ Nat.cast P.s.M) => have q8 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q7
                                                                            (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q16 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q8 q15 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                            have q41 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q16 q40
                                                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl)
                                                                            (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q41 :)
                                                                          exact Classical.byContradiction q42)))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Db.cost p none (Bundle.proj x 0 P.s.B)
   let q3 := Db.cost p (some v) (Bundle.proj x 0 P.s.B)
   let q4 := q2 - q3
   let q5 := |q4|
   let q6 : ℝ := Nat.cast P.s.M
   let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q9 := |q4|
   let q10 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q11
   let q13 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q12 (@RankCircuits.Cash.Proof.ajs ℝ q8 q14 q15)
   let q17 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q18
   let q20 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   let q21 := RankCircuits.Cash.Proof.node q20 q15
   have q22 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q15 q20) (@RankCircuits.Cash.Proof.aj ℝ q8 q21 q14)
   have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 q19 q22
   have q25 := fun (q7 : q9 = q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q23 q7
   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
   have q30 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q27 q28 q29
   let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q32 := RankCircuits.Cash.Proof.node q20 q31
   let q33 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q34 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q8 q31 q20) (@RankCircuits.Cash.Proof.aj ℝ q8 q32 q33)
   have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q16 q30) q19 q34
   have q37 := fun (q26 : q9 = -q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q35 q26
   have q38 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q4)
   have q40 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q40
   have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q43 := Grains.Proof.lower _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q44 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q45 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q46 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45)
   have q47 := Grains.Proof.pre_pos _ 21 _ q46 Grains.Proof.eps_pos
   have q48 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q48) rfl
   have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q49
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q48) rfl
   have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q48) rfl
   have q54 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q53
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 5 5 q48) rfl
   have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 10 1 q48) rfl
   have q58 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q57
   have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 11 11 q48) rfl
   have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q59
   have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre q6 22 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q60 q61) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q64 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q3)
   have q65 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q31 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q15 q31 q12 q27)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q31)) (And.left (And.right q64))
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) rfl
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q17) (@Eq.refl Bool true)
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q10) rfl
   let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q67 q68 (@RankCircuits.Cash.Proof.aj ℝ q8 q69 q31)
   have q71 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q69 q31) q33
   have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q66 q71
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q17) rfl
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q10) rfl
   have q75 := @RankCircuits.Cash.Proof.mulL ℝ _ q69 q31 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q20 q15 q21 q73 q74 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q15)
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) rfl
   have q77 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.node q69 q31) q33 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q21 q14 (RankCircuits.Cash.Proof.node q21 q14) q75 q76
     (@RankCircuits.Cash.Proof.aj ℝ q8 q21 q14)
   let q79 := |q3|
   let q80 := RankCircuits.Cash.Proof.pre q79 1 RankCircuits.Cash.Proof.eps
   let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80
   have q82 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.azl ℝ q8 q81)
   have q83 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q81)
   have q84 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q20 q81) q14
   let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 22 RankCircuits.Cash.Proof.eps)
   have q87 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.azl ℝ q8 q86)
   have q88 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.aj ℝ q8 q86 q81)
   have q89 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q86 q81) q14
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 20 q48) rfl
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 10 10 q48) rfl
   have q93 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q92
   have q94 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q93 q91
   have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @RankCircuits.Cash.Proof.normNeg ℝ _ q79 q81 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q79) q95
   let q97 := RankCircuits.Cash.Proof.pre q6 21 RankCircuits.Cash.Proof.eps
   let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97
   have q99 := @RankCircuits.Cash.Proof.ajs ℝ q8 q98 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80)
   have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q94 q96 q99
   have q101 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q100 (h (some v))
   have q103 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q2)
   have q104 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q2 _ q33 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ q2 q14 q33
     (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q28) (@RankCircuits.Cash.Proof.aj ℝ _ _ q33)) (And.left q103)
   let q105 := |q2|
   let q106 := RankCircuits.Cash.Proof.pre q105 1 RankCircuits.Cash.Proof.eps
   have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q105) q107
   have q109 := @RankCircuits.Cash.Proof.ajs ℝ q8 q98 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q106)
   have q110 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q94 q108 q109
   have q111 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q110 (h none)
   have q112 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q104 q111 (@RankCircuits.Cash.Proof.both ℝ _ _ q33 _ q98 _ _ _ q107 (@RankCircuits.Cash.Proof.ajs ℝ _ q33 q98) (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q113 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q97 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q28 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   have q115 := @RankCircuits.Cash.Proof.aj ℝ q8 q86 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q97)
   have q116 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q114 q115
   have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q97) rfl
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 21 1 q48) rfl
   have q120 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q118 q119 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q86)
   have q122 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q43 q44) (Grains.Proof.head _ _ _ _ q45) 0 1 _ 1 _ _ (Grains.Proof.nil q6) rfl
   let q123 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q124 := Grains.Proof.step _ _ _ q43 q44 0 0 _ 64 RankCircuits.Cash.Proof.eps q123 q122 rfl
   have q125 := Grains.Proof.step _ _ _ q42 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q123 q124 rfl
   have q126 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q123 q125 rfl
   have q127 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q40 0 0 _ 65536 RankCircuits.Cash.Proof.eps q123 q126 rfl
   let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q123
   have q129 := Grains.Proof.repay 1000000 65536 13 RankCircuits.Cash.Proof.eps q123 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q128) (Grains.Proof.b_one 1000000 rfl) q127 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q130 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) q48 rfl
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q123) rfl
   have q133 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q123)
   have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q132 q133
   have q135 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q129 q130 q134
   have q136 := Grains.Proof.pre_pos _ 1 _ q46 Grains.Proof.eps_pos
   have q137 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q136 rfl
   have q138 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q128
   have q139 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q123 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q140 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q139 q138
   have q141 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q135 q137 q140
   have q145 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q28
   have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q147 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q106) q14
   have q148 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q105) (RankCircuits.Cash.Proof.normNeg _ _ _ q145 q146) q147
   have q149 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q148 (And.left (And.right q103))
   have q150 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q149 q111 (@RankCircuits.Cash.Proof.both ℝ _ _ q14 _ q98 _ _ _ q107 (@RankCircuits.Cash.Proof.ajs ℝ _ q14 q98) (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q151 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q79 q3 q81 q15 _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q79) q12 (@RankCircuits.Cash.Proof.ajs ℝ _ q81 q15))
     (And.left q64)
   have q160 := fun (q1 : (¬q5 ≤ q6 ^ 22 :)) => have q63 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q143 := (fun
     (q39 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q21 q14)) => have q78 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q39 q72) q77 :);
     have q85 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q65 q78 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q83 q84) :); have q90 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 q85
     (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q88 q89) :); have q102 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q90 q101 (@RankCircuits.Cash.Proof.both ℝ _ _ q14 _ q98 q86 _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q86 q81 _ _ q86 q95 (@RankCircuits.Cash.Proof.azr ℝ _ q86)) (@RankCircuits.Cash.Proof.ajs ℝ _ q14 q98) (@RankCircuits.Cash.Proof.aj ℝ _ q86 _)) :);
     have q117 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q102 q112 q116 :); have q121 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q47 rfl) q117 q120 :); have q142 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q121 q141 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q128 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q123 _ _ (@Eq.refl Bool true)) q29) :); (RankCircuits.Cash.Proof.hfalse q142 :) :); have q158 := (fun (q144 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
     (RankCircuits.Cash.Proof.node q32 q33)) => have q152 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q151 q144 (@RankCircuits.Cash.Proof.right0 ℝ _ q32 q33 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q20 q31 _ q81 _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q15 q81 q31 _ q81 q27 (@RankCircuits.Cash.Proof.azl ℝ q8 q81)) (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q81)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q33)) :);
     have q153 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 q152 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q33 _ _ _ q88 (@RankCircuits.Cash.Proof.aj ℝ _ _ q33)) :);
     have q154 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q153 q101 (@RankCircuits.Cash.Proof.both ℝ _ _ q33 _ q98 q86 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q86 q81 _ _ q86 q95
     (@RankCircuits.Cash.Proof.azr ℝ _ q86)) (@RankCircuits.Cash.Proof.ajs ℝ _ q33 q98) (@RankCircuits.Cash.Proof.aj ℝ _ q86 _)) :);
     have q155 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q150 q154 (@RankCircuits.Cash.Proof.right1 ℝ _ q86 _ _ _ _ q114 q115) :);
     have q156 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q47 rfl) q155 q120 :); have q157 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q156 q141
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q128 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q123 _ _ (@Eq.refl Bool true)) q29) :); (RankCircuits.Cash.Proof.hfalse q157 :) :);
     (Or.elim (Or.imp q25 q37 (And.right (And.right q38))) q143 q158 :)
   exact Classical.byContradiction q160)

theorem payoff (t : P.Trade) :
    |t.payoff p| ≤ (P.s.M : ℝ)^24 := by
  cases t with
  | reset x y hx hy =>
    rw [Trade.payoff]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := P.s.L
     let q3 := Db.diff p x y
     let q4 := SlotList.total x.l (Db.rkey p)
     let q5 := SlotList.total y.l (Db.rkey p)
     let q6 := -q2 * (2 * q3 - q4 - q5)
     let q7 := |q6|
     let q8 : ℝ := Nat.cast P.s.M
     let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q11 := |q6|
     let q12 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q12) rfl
     have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q13
     let q15 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q16
     let q18 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q12
     let q19 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 q17 (@RankCircuits.Cash.Proof.ajs ℝ q10 q18 q19)
     let q21 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
     have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q5) q22
     let q24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     have q25 := @RankCircuits.Cash.Proof.aj ℝ q10 q19 (RankCircuits.Cash.Proof.node q24 q18)
     have q26 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q18 q24) q25
     have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q20 q23 q26
     have q28 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q21 q21 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q21)
     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
     have q30 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q12)
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q30 rfl
     let q32 := RankCircuits.Cash.Proof.pre q2 1 q21
     let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
     let q34 := RankCircuits.Cash.Proof.pre q2 1 q12
     let q35 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q34
     have q36 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q29 q31 (@RankCircuits.Cash.Proof.aj ℝ q10 q33 q35)
     have q37 := @RankCircuits.Cash.Proof.preL ℝ _ q2 RankCircuits.Cash.Proof.eps q15 q15 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q15)
     have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
     let q39 := RankCircuits.Cash.Proof.pre q2 1 q15
     let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     have q41 := @RankCircuits.Cash.Proof.aj ℝ q10 q40 (RankCircuits.Cash.Proof.node q33 q35)
     have q42 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q38 q36 q41
     have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ q2 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q27 q42
     let q44 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
     have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) q45
     let q47 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     let q48 := RankCircuits.Cash.Proof.node q47 q33
     have q49 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q33 q47) (@RankCircuits.Cash.Proof.aj ℝ q10 q48 q35)
     let q50 := RankCircuits.Cash.Proof.node q48 q35
     have q51 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.aj ℝ q10 q40 q50)
     have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q43 q46 q51
     have q54 := fun (q9 : q11 = q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q52 q9
     have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
     have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q34 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q59 q57
     have q61 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q56 q60 q57
     have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q43 q61) q46 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q47 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q47 _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ q47) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q64 := fun (q55 : q11 = -q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q62 q55
     have q65 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q6)
     have q67 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q68 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q67
     have q69 := Grains.Proof.lower _ _ _ q68 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q70 := Grains.Proof.lower _ _ _ q69 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q71 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q72 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q73 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72)
     have q74 := Grains.Proof.pre_pos _ 20 _ q73 Grains.Proof.eps_pos
     have q75 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
     have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q75) rfl
     have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)) q76
     have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q75) rfl
     have q79 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q77 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q78
     have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q75) rfl
     have q81 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q79 q80
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 6 q75) rfl
     have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q82
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 12 q75) rfl
     have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q84
     have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre q8 24 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q85 q86) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q91 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q90
     let q92 := RankCircuits.Cash.Proof.pre |q3| 1 RankCircuits.Cash.Proof.eps
     have q93 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
     have q94 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q3|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q91 q89) q93
     have q95 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q3)
     have q96 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q94 (And.left (And.right q95))
     have q97 := Grains.Proof.pre_pos _ 1 _ q70 Grains.Proof.eps_pos
     have q98 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q12)
     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q98 rfl
     have q100 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q92)
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q100 rfl
     let q102 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q34
     let q103 := RankCircuits.Cash.Proof.pre q2 1 q92
     let q104 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q103
     have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q101 (@RankCircuits.Cash.Proof.aj ℝ q10 q102 q104)
     have q106 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q97 rfl) q105
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q39) rfl
     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q34) rfl
     have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q44) (@Eq.refl Bool true)
     have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q32) rfl
     let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32
     have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@RankCircuits.Cash.Proof.aj ℝ q10 q111 q112)
     have q114 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q111 q112) q102
     have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q108 q114
     have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q115 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q39) rfl
     have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q44) rfl
     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q32) rfl
     have q120 := @RankCircuits.Cash.Proof.mulL ℝ _ q111 q112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q47 q33 q48 q118 q119 (@RankCircuits.Cash.Proof.aj ℝ q10 q47 q33)
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q34) rfl
     have q122 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.node q111 q112) q102 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q48 q35 q50 q120 q121 (@RankCircuits.Cash.Proof.aj ℝ q10 q48 q35)
     have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q122 (@RankCircuits.Cash.Proof.aj ℝ q10 q40 q50)
     have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q34 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q126 := @RankCircuits.Cash.Proof.right1 ℝ _ q48 q35 q102 RankCircuits.Cash.Proof.z q48 q125 (@RankCircuits.Cash.Proof.azr ℝ q10 q48)
     have q127 := @RankCircuits.Cash.Proof.right1 ℝ _ q40 q50 q102 q48 (RankCircuits.Cash.Proof.node q40 q48) q126 (@RankCircuits.Cash.Proof.aj ℝ q10 q40 q48)
     have q128 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q40 q48) q104
     have q129 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q127 q128
     have q131 := @RankCircuits.Cash.Proof.right0 ℝ _ q47 q33 q111 RankCircuits.Cash.Proof.z q33 q45 (@RankCircuits.Cash.Proof.azl ℝ q10 q33)
     let q132 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q8 24 RankCircuits.Cash.Proof.eps)
     let q133 := RankCircuits.Cash.Proof.node q40 q132
     have q134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q132 q40) q131 (@RankCircuits.Cash.Proof.aj ℝ q10 q133 q33)
     have q135 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q133 q33) q104
     have q136 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q134 q135
     let q138 := SlotList.total x.l (Db.rkey p)
     have q139 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q138)
     have q140 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q4 _ q19 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q17 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q19))
       (And.left q139)
     have q141 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q15 RankCircuits.Cash.Proof.eps q15 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q15)
     have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q141 (@Eq.refl Bool true)
     let q143 := RankCircuits.Cash.Proof.pre |q138| 1 RankCircuits.Cash.Proof.eps
     have q144 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q143)
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 (@Eq.refl Bool true)
     let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     let q147 := RankCircuits.Cash.Proof.pre q2 1 q143
     let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q147
     have q149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q145 (@RankCircuits.Cash.Proof.aj ℝ q10 q146 q148)
     have q150 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q140 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q97 rfl) q149
     have q151 := @RankCircuits.Cash.Proof.left0 ℝ _ q40 q132 q146 RankCircuits.Cash.Proof.z q132 q56 (@RankCircuits.Cash.Proof.azl ℝ q10 q132)
     have q152 := @RankCircuits.Cash.Proof.left0 ℝ _ q133 q33 q146 q132 (RankCircuits.Cash.Proof.node q132 q33) q151 (@RankCircuits.Cash.Proof.aj ℝ q10 q132 q33)
     let q153 := RankCircuits.Cash.Proof.node q148 q104
     have q154 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q132 q33) q153
     have q155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.ajs ℝ q10 q104 q148) q154
     let q157 := SlotList.total y.l (Db.rkey p)
     have q158 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q157)
     have q159 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q5 _ q24 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q23 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q24))
       (And.left q158)
     have q160 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q21 RankCircuits.Cash.Proof.eps q21 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q21)
     have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q160 (@Eq.refl Bool true)
     let q162 := RankCircuits.Cash.Proof.pre |q157| 1 RankCircuits.Cash.Proof.eps
     have q163 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q162)
     have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 (@Eq.refl Bool true)
     let q165 := RankCircuits.Cash.Proof.pre q2 1 q162
     let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
     have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q164 (@RankCircuits.Cash.Proof.aj ℝ q10 q112 q166)
     have q168 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q159 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q97 rfl) q167
     have q169 := @RankCircuits.Cash.Proof.right0 ℝ _ q112 q166 q33 RankCircuits.Cash.Proof.z q166 q58 (@RankCircuits.Cash.Proof.azl ℝ q10 q166)
     have q170 := @RankCircuits.Cash.Proof.left1 ℝ _ q132 q33 (RankCircuits.Cash.Proof.node q112 q166) q166 (RankCircuits.Cash.Proof.node q132 q166) q169 (@RankCircuits.Cash.Proof.aj ℝ q10 q132 q166)
     have q171 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q132 q166) q153
     have q172 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q170 q171
     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 1 q75) rfl
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q75) rfl
     have q176 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q175
     have q177 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q176 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q174
     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 5 q75) rfl
     have q179 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q177 q178
     have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 10 10 q75) rfl
     have q181 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q179 q180
     have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 20 1 q75) rfl
     have q183 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q182
     have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q185 := @RankCircuits.Cash.Proof.normNeg ℝ _ (|q157|) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q157|)) q184
     let q186 := RankCircuits.Cash.Proof.pre q8 21 RankCircuits.Cash.Proof.eps
     let q187 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q186
     have q188 := @RankCircuits.Cash.Proof.ajs ℝ q10 q187 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162)
     have q189 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q183 q185 q188
     have q190 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q189 (rate hp hy)
     have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q163 rfl
     have q192 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q186)
     have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 rfl
     let q194 := RankCircuits.Cash.Proof.pre q2 1 q186
     let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194
     have q196 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q165) q195
     have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q191 q193 q196
     have q198 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q190 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q97 rfl) q197
     have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q201 := @RankCircuits.Cash.Proof.normNeg ℝ _ (|q138|) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q143) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q138|)) q200
     have q202 := @RankCircuits.Cash.Proof.ajs ℝ q10 q187 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q143)
     have q203 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q183 q201 q202
     have q204 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q203 (rate hp hx)
     have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q144 rfl
     have q206 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q147) q195
     have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q193 q206
     have q208 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q204 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q97 rfl) q207
     have q209 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q210 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q194 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q211 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q194
     have q212 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q210 (@RankCircuits.Cash.Proof.aj ℝ q10 q104 q211)
     let q213 := RankCircuits.Cash.Proof.node q104 q211
     have q214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q209 q212 (@RankCircuits.Cash.Proof.azl ℝ q10 q213)
     have q215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q214 (@RankCircuits.Cash.Proof.aj ℝ q10 q132 q213)
     have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q218 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q3|)) q217
     let q219 := RankCircuits.Cash.Proof.pre q8 20 RankCircuits.Cash.Proof.eps
     have q220 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q219) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q92)
     have q221 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q181 q218 q220
     have q222 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q221 (@diff _ _ hp qi1 x y)
     have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q100 rfl
     have q224 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q219)
     have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q224 rfl
     let q226 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q219)
     have q227 := @RankCircuits.Cash.Proof.aj ℝ q10 q226 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q103)
     have q228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q225 q223 q227
     have q229 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q222 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q97 rfl) q228
     have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 20 4 q75) rfl
     have q232 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q231 q225 (@RankCircuits.Cash.Proof.aj ℝ q10 q132 q226)
     have q233 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (RankCircuits.Cash.Proof.preB q8 _ _ _ 20 1 q75)
     have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q233 rfl
     have q235 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q132 q226) q211
     have q236 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q232 q234 q235
     have q238 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72) 1 4 _ 3 _ _ (Grains.Proof.nil q8) rfl
     let q239 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
     let q240 := RankCircuits.Cash.Proof.pre q8 4 RankCircuits.Cash.Proof.eps
     have q241 := Grains.Proof.step _ _ _ q70 q71 0 0 _ 192 q239 q240 q238 rfl
     have q242 := Grains.Proof.step _ _ _ q69 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 6143 q239 q240 q241 rfl
     let q243 := RankCircuits.Cash.Proof.pre q2 1 q239
     have q244 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 196576 q243 q240 q242 rfl
     have q245 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q67 0 0 _ 196576 q243 q240 q244 rfl
     let q246 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q240
     have q247 := Grains.Proof.repay 1000000 196576 13 q243 q240 (RankCircuits.Cash.Proof.node q246 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q243))
       (Grains.Proof.b_one 1000000 rfl) q245 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q248 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q240) rfl
     have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q243) rfl
     let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q240
     let q252 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q243
     have q253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@RankCircuits.Cash.Proof.aj ℝ q10 q251 q252)
     have q254 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q247 q248 q253
     have q255 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72) 0 4 _ 4 _ _ (Grains.Proof.nil q8) rfl
     have q256 := Grains.Proof.step _ _ _ q70 q71 0 0 _ 256 RankCircuits.Cash.Proof.eps q240 q255 rfl
     have q257 := Grains.Proof.step _ _ _ q69 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 8191 RankCircuits.Cash.Proof.eps q240 q256 rfl
     let q258 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q259 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262112 q258 q240 q257 rfl
     have q260 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q67 0 0 _ 262112 q258 q240 q259 rfl
     have q261 := Grains.Proof.repay 1000000 262112 13 q258 q240 (RankCircuits.Cash.Proof.node q246 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q258))
       (Grains.Proof.b_one 1000000 rfl) q260 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q246)
     have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q258) rfl
     let q263 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q258
     have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q262 (@RankCircuits.Cash.Proof.aj ℝ q10 q251 q263)
     have q265 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q261 q248 q264
     have q266 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q240 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q267 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q240
     have q268 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q266 (@RankCircuits.Cash.Proof.aj ℝ q10 q267 q263)
     have q269 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q267 q263) q252
     have q270 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q268 q269
     have q271 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q254 q265 q270
     have q272 := Grains.Proof.pre_pos _ 4 _ q73 Grains.Proof.eps_pos
     have q273 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q272 rfl
     have q274 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q240 (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q275 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q274 (@RankCircuits.Cash.Proof.aj ℝ q10 q246 q263)
     have q276 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q246 q263) q252
     have q277 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q275 q276
     have q278 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q271 q273 q277
     let q282 := RankCircuits.Cash.Proof.node q47 q112
     let q283 := RankCircuits.Cash.Proof.node q282 q102
     have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q285 := @RankCircuits.Cash.Proof.normNeg ℝ _ (-q157) q24 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q23 q284
     have q286 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
     have q287 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q157|)) q285 q286
     have q288 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q287 (And.left (And.right q158))
     have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
     have q290 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q258) q33 q166
       (RankCircuits.Cash.Proof.node q33 q166) q289 q164 (@RankCircuits.Cash.Proof.aj ℝ q10 q33 q166)
     have q291 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q288 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q97 rfl) q290
     have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q293 := @RankCircuits.Cash.Proof.normNeg ℝ _ (-q138) q19 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q17 q292
     have q294 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
     have q295 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q138|)) q293 q294
     have q296 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q295 (And.left (And.right q139))
     have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
     have q298 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q258) q40 q148
       (RankCircuits.Cash.Proof.node q40 q148) q297 q145 (@RankCircuits.Cash.Proof.aj ℝ q10 q40 q148)
     have q299 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q296 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q97 rfl) q298
     have q300 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q3|)) q91 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
       (And.left q95)
     have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q98 rfl
     have q302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q301 q101 (@RankCircuits.Cash.Proof.aj ℝ q10 q35 q104)
     have q303 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q300 (Grains.Proof.pos (⟨2, 0, 0⟩) _ q97 rfl) q302
     have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q39) rfl
     have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q44) rfl
     have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q32) rfl
     have q307 := @RankCircuits.Cash.Proof.mulL ℝ _ q47 q112 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47 q112 q282 q305 q306 (@RankCircuits.Cash.Proof.aj ℝ q10 q47 q112)
     have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q34) rfl
     have q309 := @RankCircuits.Cash.Proof.mulL ℝ _ q282 q102 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q282 q102 q283 q307 q308 (@RankCircuits.Cash.Proof.aj ℝ q10 q282 q102)
     have q310 := @RankCircuits.Cash.Proof.mulL ℝ _ q146 q283 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146 q283 (RankCircuits.Cash.Proof.node q146 q283) q304 q309 (@RankCircuits.Cash.Proof.aj ℝ q10 q146 q283)
     have q311 := @RankCircuits.Cash.Proof.right1 ℝ _ q282 q102 q35 RankCircuits.Cash.Proof.z q282 q59 (@RankCircuits.Cash.Proof.azr ℝ q10 q282)
     have q312 := @RankCircuits.Cash.Proof.right1 ℝ _ q146 q283 q35 q282 (RankCircuits.Cash.Proof.node q146 q282) q311 (@RankCircuits.Cash.Proof.aj ℝ q10 q146 q282)
     have q313 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q146 q282) q104
     have q314 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q312 q313
     have q316 := @RankCircuits.Cash.Proof.right0 ℝ _ q47 q112 q111 RankCircuits.Cash.Proof.z q112 q45 (@RankCircuits.Cash.Proof.azl ℝ q10 q112)
     let q317 := RankCircuits.Cash.Proof.node q146 q132
     have q318 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q132 q146) q316 (@RankCircuits.Cash.Proof.aj ℝ q10 q317 q112)
     have q319 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q317 q112) q104
     have q320 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q318 q319
     have q331 := fun (q1 : (¬q7 ≤ q8 ^ 24 :)) => have q88 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q87 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q280 := (fun
       (q66 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q40 q50)) => have q124 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q66 q116) q123 :);
       have q130 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q106 q124 q129 :); have q137 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q88 q130 q136 :);
       have q156 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q137 q150 q155 :);
       have q173 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q156 q168 q172 :);
       have q199 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q173 q198 (@RankCircuits.Cash.Proof.both ℝ _ _ q153 _ q195 q132 _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q132 q166 _ _ q132 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q165 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q132)) (@RankCircuits.Cash.Proof.left1 ℝ _ q148 q104 q195 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q104 q195) (@RankCircuits.Cash.Proof.aj ℝ _ q148 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q132 _)) :);
       have q216 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q199 q208 q215 :);
       have q230 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q216 q229 (@RankCircuits.Cash.Proof.both ℝ _ q132 q213 q226 _ _ q211 _ (@RankCircuits.Cash.Proof.aj ℝ _ q132 q226)
       (@RankCircuits.Cash.Proof.left0 ℝ _ q104 q211 _ _ q211 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q103 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q211)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q211)) :);
       have q237 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q74 rfl) q230 q236 :); have q279 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q237 q278
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q252 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q246 q263 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q240 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q258 _ _
       (@Eq.refl Bool true)) q57) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q243 _ _ (@Eq.refl Bool true)) q57) :); (RankCircuits.Cash.Proof.hfalse q279 :) :); have q329 := (fun
       (q281 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q146 q283)) => have q315 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q303
       (RankCircuits.Cash.Proof.heqMul _ _ _ q281 q310) q314 :); have q321 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q88 q315 q320 :);
       have q322 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q299 q321 (@RankCircuits.Cash.Proof.both ℝ _ q40 q148 _ q104 _ q153 _
       (@RankCircuits.Cash.Proof.right0 ℝ _ q317 q112 q40 q132 _ (@RankCircuits.Cash.Proof.right0 ℝ _ q146 q132 q40 _ q132 q56 (@RankCircuits.Cash.Proof.azl ℝ q10 q132)) (@RankCircuits.Cash.Proof.aj ℝ _ q132 q112))
       (@RankCircuits.Cash.Proof.aj ℝ _ q148 q104) (@RankCircuits.Cash.Proof.aj ℝ _ _ q153)) :); have q323 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q291 q322
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ q153 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q132 q112 _ q166 _ (@RankCircuits.Cash.Proof.left0 ℝ _ q33 q166 q112 _ q166 q58 (@RankCircuits.Cash.Proof.azl ℝ q10 q166))
       (@RankCircuits.Cash.Proof.aj ℝ q10 q132 q166)) q171) :); have q324 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q323 q198
       (@RankCircuits.Cash.Proof.both ℝ _ _ q153 _ q195 q132 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q132 q166 _ _ q132 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q165 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q132))
       (@RankCircuits.Cash.Proof.left1 ℝ _ q148 q104 q195 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q104 q195) (@RankCircuits.Cash.Proof.aj ℝ _ q148 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q132 _)) :);
       have q325 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q324 q208 q215 :);
       have q326 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q325 q229 (@RankCircuits.Cash.Proof.both ℝ _ q132 q213 q226 _ _ q211 _ (@RankCircuits.Cash.Proof.aj ℝ q10 q132 q226)
       (@RankCircuits.Cash.Proof.left0 ℝ _ q104 q211 _ _ q211 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q103 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q211)) q235) :);
       have q327 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q74 rfl) q326 q236 :); have q328 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q327 q278
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q252 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q246 q263 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q240 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q258 _ _
       (@Eq.refl Bool true)) q57) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q243 _ _ (@Eq.refl Bool true)) q57) :); (RankCircuits.Cash.Proof.hfalse q328 :) :); (Or.elim (Or.imp q54 q64 (And.right (And.right q65))) q280 q329 :)
     exact Classical.byContradiction q331)
  | split f g earn =>
    cases earn
    · rw [Trade.payoff]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 : ℝ := Nat.cast P.s.M
                          let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|0|)) q5
                          have q7 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps))
                          have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q6 q7
                          have q10 := fun (q3 : @Eq ℝ (|0|) 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q8 q3
                          have q13 := fun (q11 : @Eq ℝ (|0|) (-0)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                            (@RankCircuits.Cash.Proof.normZero ℝ q4) (@RankCircuits.Cash.Proof.azl ℝ _ _)) q6 q7) q11
                          have q14 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q4 0)
                          have q16 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                          have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q16
                          have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                          have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                          have q20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                          have q21 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                          have q22 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21)
                          have q23 := Grains.Proof.pre_pos _ 24 _ q22 Grains.Proof.eps_pos
                          have q24 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                          have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q24) rfl
                          have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q25
                          have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q24) rfl
                          have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q27
                          have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q24) rfl
                          have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                          have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q24) rfl
                          have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
                          have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q24) rfl
                          have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
                          have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|0|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q34 q35) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                          have q38 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps)
                          have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                          have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                          have q43 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps)
                          have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
                          have q46 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                          have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q51 := fun (q1 : (¬|0| ≤ q2 ^ 24 :)) => have q37 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q49 := (fun
                            (q15 : @RankCircuits.Cash.Proof.Holds ℝ _ RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps))) =>
                            have q41 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q15 q40) q39 :); have q42 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q37 q41
                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q45 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                            (⟨1, 0, 0⟩) _ q23 rfl) q42 q44 :); have q48 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q45 q46 q47 :); (RankCircuits.Cash.Proof.hfalse q48 :) :); (Or.elim (Or.imp q10 q13 (And.right (And.right q14))) q49 q49 :)
                          exact Classical.byContradiction q51)
    · exact hp.rebate _
  | «cash» d a x g =>
    rw [Trade.payoff]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := P.s.L
     let q3 := SlotList.total x.l (Db.rkey p)
     let q4 := Coupon.ask d (Catalog.offer P.C) p x
     let q5 := 1 + Scale.disc P.s
     let q6 := (q2 * q3 - 2 * q2 * q4 - d.S) / q5
     let q7 := |q6|
     let q8 : ℝ := Nat.cast P.s.M
     let q10 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q11 := |q6|
     let q12 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q13 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q12)
     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
     have q15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q14
     have q16 := @RankCircuits.Cash.Proof.epsL ℝ q10 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q16 rfl
     have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q10 2) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q2) q17
     let q19 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q20 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q19)
     have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q20 (@Eq.refl Bool true)
     have q22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q21
     let q23 := RankCircuits.Cash.Proof.pre q2 1 q19
     have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q23 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q24) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     let q26 := RankCircuits.Cash.Proof.pre d.S 1 RankCircuits.Cash.Proof.eps
     have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 d.S) q27
     have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 q28 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q30 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q31 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q30)
     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q31) (@Eq.refl Bool true)
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 q12 q30 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ q30 q30 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q30))) rfl
     have q34 := RankCircuits.Cash.Proof.preL d.S _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q30)
     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
     let q36 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3 1 q30)
     let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     let q38 := RankCircuits.Cash.Proof.pre d.S 1 q30
     let q39 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     have q40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@RankCircuits.Cash.Proof.ajs ℝ q10 q37 q39)
     have q41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q40 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q5⁻¹)) q41
     have q43 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q5) q42
     let q44 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
     have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) q45
     let q47 := RankCircuits.Cash.Proof.node q39 q37
     let q48 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q4 1 q30)
     let q49 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q48
     let q50 := RankCircuits.Cash.Proof.node q47 q49
     let q51 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q43 q46 (@RankCircuits.Cash.Proof.ajs ℝ q10 q50 q51)
     have q54 := fun (q9 : q11 = q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q52 q9
     have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q48 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q57 := @RankCircuits.Cash.Proof.azl ℝ q10 RankCircuits.Cash.Proof.z
     have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q59 q57
     have q61 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q60 q56 q57
     have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q43 q61) q46 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q51)
     have q64 := fun (q55 : q11 = -q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q62 q55
     have q65 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q6)
     have q67 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q68 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q67
     have q69 := Grains.Proof.lower _ _ _ q68 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q70 := Grains.Proof.lower _ _ _ q69 (@Grains.Proof.head _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q71 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q72 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ q2 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q73 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72)
     have q74 := Grains.Proof.pre_pos _ 5 _ q73 Grains.Proof.eps_pos
     have q75 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 d.S)
     have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     have q78 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |d.S| 1 RankCircuits.Cash.Proof.eps)) q77
     have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|d.S|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q28 q76) q78
     have q80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q79 (And.left (And.right q75))
     have q81 := @RankCircuits.Cash.Proof.epsL ℝ q10 RankCircuits.Cash.Proof.eps
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q81) rfl
     have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q8 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q8)) q82
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q81) rfl
     have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q84
     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 1 q81) rfl
     have q87 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q86
     have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 (RankCircuits.Cash.Proof.pre |d.S| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|d.S|)) q88
     have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q87 q89 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (S_le _ a)
     have q92 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q80 q91 (@RankCircuits.Cash.Proof.left1 ℝ _ q77 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.azr ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ q77 _))
     have q93 := Grains.Proof.pre_pos _ 1 _ q69 Grains.Proof.eps_pos
     let q94 : ℝ := Nat.cast P.s.l
     have q95 := RankCircuits.Cash.Proof.preR q94 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q26)
     have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
     have q97 := @RankCircuits.Cash.Proof.epsR ℝ q10 (RankCircuits.Cash.Proof.pre q8 5 RankCircuits.Cash.Proof.eps)
     have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q94 _ _ _ 1 q97) rfl
     let q99 := RankCircuits.Cash.Proof.pre q94 1 q26
     let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
     let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q94 1 (RankCircuits.Cash.Proof.pre q8 5 RankCircuits.Cash.Proof.eps))
     have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q98 (@RankCircuits.Cash.Proof.aj ℝ q10 q100 q101)
     have q103 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q92 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) q102
     have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 3 3 q81) rfl
     have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 1 q81) rfl
     have q106 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q105
     have q107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q106 q104
     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 6 6 q81) rfl
     have q109 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q107 q108
     have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 12 12 q81) rfl
     have q111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q109 q110
     let q112 := RankCircuits.Cash.Proof.pre q8 24 RankCircuits.Cash.Proof.eps
     have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q114 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q7) (RankCircuits.Cash.Proof.normNeg _ _ _ q111 q113) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q112) rfl
     have q117 := RankCircuits.Cash.Proof.preR q94 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q112)
     have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q117 rfl
     let q119 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112
     let q120 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q94 1 q112)
     have q121 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q116 q118 (@RankCircuits.Cash.Proof.aj ℝ q10 q119 q120)
     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q44) (@Eq.refl Bool true)
     have q123 := RankCircuits.Cash.Proof.preR q94 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q44)
     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
     let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     let q126 := RankCircuits.Cash.Proof.pre q94 1 q44
     let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126
     have q128 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q122 q124 (@RankCircuits.Cash.Proof.ajs ℝ q10 q125 q127)
     have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q128 (@RankCircuits.Cash.Proof.both ℝ _ q119 q120 q127 q125 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q119 q127) (@RankCircuits.Cash.Proof.ajs ℝ _ q120 q125)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q130 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
     have q131 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q130 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q135 := @RankCircuits.Cash.Proof.normNeg ℝ _ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q4) q134
     let q136 := RankCircuits.Cash.Proof.pre |q4| 1 RankCircuits.Cash.Proof.eps
     have q137 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
     have q138 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q4|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q135 q133) q137
     have q139 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q4)
     have q140 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q138 (And.left (And.right q139))
     have q141 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q19 RankCircuits.Cash.Proof.eps q19 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q19)
     have q142 := @RankCircuits.Cash.Proof.preR ℝ _ q94 q19 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) q23 1 q141
     have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q142 (@Eq.refl Bool true)
     have q144 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q136 RankCircuits.Cash.Proof.eps q136 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q136)
     have q145 := @RankCircuits.Cash.Proof.preR ℝ _ q94 q136 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q2 1 q136) 1 q144
     have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q145 (@Eq.refl Bool true)
     have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q143 q146 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q148 := Grains.Proof.pre_pos _ 1 _ q70 Grains.Proof.eps_pos
     have q149 := Grains.Proof.pos (⟨2, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q69 q148) rfl
     have q150 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q140 q149 q147
     let q152 := q94⁻¹
     let q153 := RankCircuits.Cash.Proof.pre q152 1 RankCircuits.Cash.Proof.eps
     let q154 := RankCircuits.Cash.Proof.pre q94 1 RankCircuits.Cash.Proof.eps
     have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q154) rfl
     have q156 := RankCircuits.Cash.Proof.preR q94 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q153)
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q156 rfl
     let q158 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q154
     let q159 := RankCircuits.Cash.Proof.pre q94 1 q153
     have q160 := @RankCircuits.Cash.Proof.aj ℝ q10 q158 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159)
     have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q157 q160
     have q163 := RankCircuits.Cash.Proof.preL q94 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q153)
     have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
     let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
     have q166 := @RankCircuits.Cash.Proof.ajs ℝ q10 q165 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q167 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 q94) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q152) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) q164 q166
     have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
     have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q159) (@Eq.refl Bool true)
     have q170 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q165
     have q171 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q165 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q165 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q165) q168 q169 q170
     have q174 := fun (q151 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q153))) => have q162 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q151 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) q161 :); have q172 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q162
       (RankCircuits.Cash.Proof.heqMul _ _ _ q167 q171) (@RankCircuits.Cash.Proof.both ℝ _ q158 _ _ q165 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q158 _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q159 _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q173 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q172 q131 (@RankCircuits.Cash.Proof.both ℝ _ _ q158 _ _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q154 _ _ (@Eq.refl Bool true)) q57) :); (RankCircuits.Cash.Proof.hfalse q173 :)
     have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q175 q176 q57
     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q38) rfl
     have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q36) rfl
     have q180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q179 (@RankCircuits.Cash.Proof.aj ℝ q10 q39 q37)
     have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q48) rfl
     have q182 := @RankCircuits.Cash.Proof.mulL ℝ _ q47 q49 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q47 q49 q50 q180 q181 (@RankCircuits.Cash.Proof.aj ℝ q10 q47 q49)
     have q183 := RankCircuits.Cash.Proof.preR q152 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q30)
     have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL d.S _ _ _ 1 q183) (@Eq.refl Bool true)
     have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ q153 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q3 q30 q153 _ 1 q183)) rfl
     let q186 := RankCircuits.Cash.Proof.pre q152 1 q30
     let q187 := RankCircuits.Cash.Proof.pre d.S 1 q186
     let q188 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187
     let q189 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3 1 q186)
     let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q189
     have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q184 q185 (@RankCircuits.Cash.Proof.ajs ℝ q10 q188 q190)
     have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ q153 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q4 q30 q153 q186 1 q183)) rfl
     let q193 := RankCircuits.Cash.Proof.node q190 q188
     let q194 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q4 1 q186)
     let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q194
     have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q191 q192 (@RankCircuits.Cash.Proof.aj ℝ q10 q193 q195)
     have q197 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q182 q196 (@RankCircuits.Cash.Proof.ajs ℝ _ q50 _)
     let q198 := RankCircuits.Cash.Proof.node q51 q195
     have q199 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q195) (@RankCircuits.Cash.Proof.aj ℝ q10 q193 q198)
     let q200 := RankCircuits.Cash.Proof.pre q7 1 q153
     let q201 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q200
     let q202 := RankCircuits.Cash.Proof.node q201 q37
     have q203 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q201 q37) (@RankCircuits.Cash.Proof.aj ℝ q10 q39 q202)
     let q204 := RankCircuits.Cash.Proof.node q39 q202
     have q205 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q203 (@RankCircuits.Cash.Proof.aj ℝ q10 q204 q49)
     have q206 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q193 q198) (RankCircuits.Cash.Proof.node q204 q49)
     have q207 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q199 q205 q206
     have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q44) rfl
     have q209 := RankCircuits.Cash.Proof.preL q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q153)
     have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q209 rfl
     have q211 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153) q51 q51 q201 (RankCircuits.Cash.Proof.node q51 q201) q208 q210
       (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q201)
     have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q211 q197 q207
     have q214 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q10) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q152) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q30) rfl
     have q216 := RankCircuits.Cash.Proof.preL q152 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q10 q30)
     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 rfl
     let q218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
     let q219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q186
     have q220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q217 (@RankCircuits.Cash.Proof.ajs ℝ q10 q218 q219)
     have q221 := @RankCircuits.Cash.Proof.ajs ℝ q10 q219 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q222 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q219) q218
     have q223 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q221 q222
     have q224 := Grains.Proof.invert _ _ _ _ _ q214 (@RankCircuits.Cash.Proof.normAtom ℝ q10 (q5⁻¹)) (Grains.Proof.of_neg_false _ _ q177 q174) q220 q223
     have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q23) (@Eq.refl Bool true)
     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q26) rfl
     let q227 := RankCircuits.Cash.Proof.pre q2 1 q12
     have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q227) (@Eq.refl Bool true)
     let q229 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q227
     let q230 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     have q231 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q228 q226 (@RankCircuits.Cash.Proof.aj ℝ q10 q229 q230)
     let q232 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q23
     have q233 := @RankCircuits.Cash.Proof.aj ℝ q10 q232 (RankCircuits.Cash.Proof.node q229 q230)
     have q234 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q225 q231 q233
     have q235 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q186 RankCircuits.Cash.Proof.eps q186 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q186)
     have q236 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q186 q19 (RankCircuits.Cash.Proof.pre q4 1 q186) 1 q235
     have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q236 (@Eq.refl Bool true)
     have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q186 q12 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q3 q186 _ q186 1
       (@RankCircuits.Cash.Proof.epsR ℝ q10 q186))) rfl
     have q239 := RankCircuits.Cash.Proof.preR d.S _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q186)
     have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q239 (@Eq.refl Bool true)
     let q241 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q189
     let q242 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187
     have q243 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q238 q240 (@RankCircuits.Cash.Proof.aj ℝ q10 q241 q242)
     have q244 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q237 q243 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q245 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q244 (@RankCircuits.Cash.Proof.both ℝ _ q232 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q241 q242 q232 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q232 q241)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q242)) (@RankCircuits.Cash.Proof.left1 ℝ _ q229 q230 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q230 _) (@RankCircuits.Cash.Proof.aj ℝ _ q229 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q30 q19 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q4 q30 _ q30 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q30))) rfl
     have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q30 q12 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q3 q30 _ q30 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q30))) rfl
     have q248 := RankCircuits.Cash.Proof.preR d.S _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q30)
     have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q248 rfl
     let q250 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36
     let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q252 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q247 q249 (@RankCircuits.Cash.Proof.ajs ℝ q10 q250 q251)
     let q253 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q48
     let q254 := RankCircuits.Cash.Proof.node q251 q250
     have q255 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q246 q252 (@RankCircuits.Cash.Proof.ajs ℝ q10 q253 q254)
     have q256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q255 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q257 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q258 := @RankCircuits.Cash.Proof.right1 ℝ _ q232 q241 q190 RankCircuits.Cash.Proof.z q232 q257 (@RankCircuits.Cash.Proof.azr ℝ q10 q232)
     have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q260 := @RankCircuits.Cash.Proof.both ℝ _ q190 q188 (RankCircuits.Cash.Proof.node q232 q241) q242 q232 RankCircuits.Cash.Proof.z q232 q258 q259 (@RankCircuits.Cash.Proof.azr ℝ q10 q232)
     have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q194 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q262 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q194
     have q263 := @RankCircuits.Cash.Proof.right0 ℝ _ q262 q230 q195 RankCircuits.Cash.Proof.z q230 q261 (@RankCircuits.Cash.Proof.azl ℝ q10 q230)
     let q264 := RankCircuits.Cash.Proof.node q51 q229
     have q265 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q229) q263 (@RankCircuits.Cash.Proof.aj ℝ q10 q264 q230)
     have q266 := @RankCircuits.Cash.Proof.aj ℝ q10 q232 (RankCircuits.Cash.Proof.node q264 q230)
     have q267 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q260 q265 q266
     have q268 := @RankCircuits.Cash.Proof.left1 ℝ _ q201 q37 q250 RankCircuits.Cash.Proof.z q201 q59 (@RankCircuits.Cash.Proof.azr ℝ q10 q201)
     have q269 := @RankCircuits.Cash.Proof.both ℝ _ q39 q202 q251 q250 RankCircuits.Cash.Proof.z q201 q201 q58 q268 (@RankCircuits.Cash.Proof.azl ℝ q10 q201)
     have q270 := @RankCircuits.Cash.Proof.both ℝ _ q204 q49 q254 q253 q201 RankCircuits.Cash.Proof.z q201 q269 q56 (@RankCircuits.Cash.Proof.azr ℝ q10 q201)
     have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q267 q270 (@RankCircuits.Cash.Proof.aj ℝ _ _ q201)
     have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q123 rfl
     have q274 := @RankCircuits.Cash.Proof.preR ℝ _ q94 q227 RankCircuits.Cash.Proof.eps q227 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q227)
     have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q274 (@Eq.refl Bool true)
     let q276 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126
     let q277 := RankCircuits.Cash.Proof.pre q94 1 q227
     let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q277
     have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q273 q275 (@RankCircuits.Cash.Proof.ajs ℝ q10 q276 q278)
     have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q95 rfl
     let q281 := RankCircuits.Cash.Proof.node q278 q276
     let q282 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99
     have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q280 (@RankCircuits.Cash.Proof.aj ℝ q10 q281 q282)
     have q284 := @RankCircuits.Cash.Proof.preR ℝ _ q94 q23 RankCircuits.Cash.Proof.eps q23 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q23)
     have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q284 (@Eq.refl Bool true)
     let q286 := RankCircuits.Cash.Proof.pre q94 1 q23
     let q287 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q286
     let q288 := RankCircuits.Cash.Proof.node q281 q282
     have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q285 q283 (@RankCircuits.Cash.Proof.ajs ℝ q10 q287 q288)
     have q290 := @RankCircuits.Cash.Proof.preR ℝ _ q94 q200 RankCircuits.Cash.Proof.eps q200 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q200)
     have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q290 (@Eq.refl Bool true)
     let q292 := RankCircuits.Cash.Proof.pre q94 1 q200
     have q293 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q288 q287) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q292)
     have q294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q289 q291 q293
     have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q44) (@Eq.refl Bool true)
     have q297 := RankCircuits.Cash.Proof.preR q7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q153)
     have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q94 _ _ _ 1 q297) rfl
     have q299 := @RankCircuits.Cash.Proof.aj ℝ q10 q51 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q292)
     have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q296 q298 q299
     have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q99) (@Eq.refl Bool true)
     have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q277) (@Eq.refl Bool true)
     have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q126) (@Eq.refl Bool true)
     let q305 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q277
     have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q303 q304 (@RankCircuits.Cash.Proof.aj ℝ q10 q305 q127)
     let q307 := RankCircuits.Cash.Proof.node q305 q127
     have q308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q302 (@RankCircuits.Cash.Proof.aj ℝ q10 q307 q100)
     have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q44) rfl
     have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q286) (@Eq.refl Bool true)
     let q311 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q286
     have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@RankCircuits.Cash.Proof.aj ℝ q10 q125 q311)
     have q313 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q307 q100) (RankCircuits.Cash.Proof.node q125 q311)
     have q314 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q312 q313
     have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q277) rfl
     have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q126) rfl
     have q317 := @RankCircuits.Cash.Proof.mulL ℝ _ q305 q127 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q278 q276 q281 q315 q316 (@RankCircuits.Cash.Proof.aj ℝ q10 q278 q276)
     have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q99) rfl
     have q319 := @RankCircuits.Cash.Proof.mulL ℝ _ q307 q100 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q281 q282 q288 q317 q318 (@RankCircuits.Cash.Proof.aj ℝ q10 q281 q282)
     have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q44) rfl
     have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q286) rfl
     have q322 := @RankCircuits.Cash.Proof.mulL ℝ _ q125 q311 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q51 q287 (RankCircuits.Cash.Proof.node q51 q287) q320 q321 (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q287)
     have q323 := @RankCircuits.Cash.Proof.aj ℝ q10 q288 (RankCircuits.Cash.Proof.node q51 q287)
     have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q319 q322 q323
     have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q286 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q327 := @RankCircuits.Cash.Proof.right1 ℝ _ q51 q287 q311 RankCircuits.Cash.Proof.z q51 q326 (@RankCircuits.Cash.Proof.azr ℝ q10 q51)
     let q328 := RankCircuits.Cash.Proof.pre q94 1 (RankCircuits.Cash.Proof.pre q2 1 q136)
     let q329 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q328
     let q330 := RankCircuits.Cash.Proof.node q278 q329
     have q331 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q329 q278) (@RankCircuits.Cash.Proof.aj ℝ q10 q330 q276)
     let q332 := RankCircuits.Cash.Proof.node q330 q276
     have q333 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q331 (@RankCircuits.Cash.Proof.aj ℝ q10 q332 q282)
     have q334 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q332 q282) q51
     have q335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q333 q327 q334
     have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 10 10 q81) rfl
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 5 q81) rfl
     have q339 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q87 q338
     have q340 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q339 q337
     have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q342 := @RankCircuits.Cash.Proof.normNeg ℝ _ (|q4|) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q136) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q4|)) q341
     let q343 := RankCircuits.Cash.Proof.pre q8 20 RankCircuits.Cash.Proof.eps
     have q344 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q343) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q136)
     have q345 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q340 q342 q344
     have q346 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q345 (ask hp d x)
     have q347 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q343)
     have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q94 _ _ _ 1 q347) (@Eq.refl Bool true)
     have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q145 rfl
     let q350 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q94 1 (RankCircuits.Cash.Proof.pre q2 1 q343))
     have q351 := @RankCircuits.Cash.Proof.ajs ℝ q10 q350 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q328)
     have q352 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q349 q351
     have q353 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q346 q149 q352
     have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q328 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q355 := @RankCircuits.Cash.Proof.left1 ℝ _ q278 q329 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q328) RankCircuits.Cash.Proof.z q278 q354 (@RankCircuits.Cash.Proof.azr ℝ q10 q278)
     have q356 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q355 (@RankCircuits.Cash.Proof.aj ℝ q10 q278 q276)
     have q357 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q356 (@RankCircuits.Cash.Proof.aj ℝ q10 q281 q282)
     have q358 := @RankCircuits.Cash.Proof.aj ℝ q10 q288 (RankCircuits.Cash.Proof.node q51 q350)
     have q359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q350) q358
     have q361 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q362 := @RankCircuits.Cash.Proof.left1 ℝ _ q119 q127 q276 RankCircuits.Cash.Proof.z q119 q361 (@RankCircuits.Cash.Proof.azr ℝ q10 q119)
     let q363 := RankCircuits.Cash.Proof.node q278 q119
     have q364 := @RankCircuits.Cash.Proof.right1 ℝ _ q278 q276 (RankCircuits.Cash.Proof.node q119 q127) q119 q363 q362 (@RankCircuits.Cash.Proof.aj ℝ q10 q278 q119)
     have q365 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q364 (@RankCircuits.Cash.Proof.aj ℝ q10 q363 q282)
     let q366 := RankCircuits.Cash.Proof.node q350 q120
     have q367 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.ajs ℝ q10 q120 q350) (@RankCircuits.Cash.Proof.azl ℝ q10 q366)
     have q368 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q363 q282) q366
     have q369 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q365 q367 q368
     let q371 := SlotList.total x.l (Db.rkey p)
     have q372 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q10 q371)
     have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q374 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (@RankCircuits.Cash.Proof.normAtom ℝ q10 q3) q373
     let q375 := RankCircuits.Cash.Proof.pre |q371| 1 RankCircuits.Cash.Proof.eps
     let q376 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q375
     have q377 := @RankCircuits.Cash.Proof.ajs ℝ q10 q376 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
     have q378 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q371|)) q374 q377
     have q379 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q378 (And.left q372)
     have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 20 1 q81) rfl
     have q381 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q340 (@RankCircuits.Cash.Proof.normAtom ℝ q10 q8) q380
     have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q375 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q383 := @RankCircuits.Cash.Proof.normNeg ℝ _ (|q371|) q376 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q375) (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q371|)) q382
     let q384 := RankCircuits.Cash.Proof.pre q8 21 RankCircuits.Cash.Proof.eps
     have q385 := @RankCircuits.Cash.Proof.ajs ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q384) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q375)
     have q386 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q381 q383 q385
     have q387 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q386 (rate hp g)
     have q388 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q379 q387 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q376 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q376 _ _ q382 (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q389 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q12 RankCircuits.Cash.Proof.eps q12 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q12)
     have q390 := @RankCircuits.Cash.Proof.preR ℝ _ q94 q12 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) q227 1 q389
     have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q390 (@Eq.refl Bool true)
     have q392 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q384)
     have q393 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q94 _ _ _ 1 q392) (@Eq.refl Bool true)
     have q394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q391 q393 (@RankCircuits.Cash.Proof.aj ℝ _ q305 _)
     have q395 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q69 q148) rfl
     have q396 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q388 q395 q394
     have q397 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q277 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q398 := @RankCircuits.Cash.Proof.left0 ℝ _ q278 q119 q305 RankCircuits.Cash.Proof.z q119 q397 (@RankCircuits.Cash.Proof.azl ℝ q10 q119)
     let q399 := RankCircuits.Cash.Proof.node q119 q282
     have q400 := @RankCircuits.Cash.Proof.left0 ℝ _ q363 q282 q305 q119 q399 q398 (@RankCircuits.Cash.Proof.aj ℝ q10 q119 q282)
     have q401 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q400 (@RankCircuits.Cash.Proof.aj ℝ q10 q399 q366)
     let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q94 1 (RankCircuits.Cash.Proof.pre q2 1 q384))
     have q403 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q399 q366) q402
     have q404 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q401 q403
     have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q407 := @RankCircuits.Cash.Proof.right1 ℝ _ q119 q282 q100 RankCircuits.Cash.Proof.z q119 q406 (@RankCircuits.Cash.Proof.azr ℝ q10 q119)
     have q408 := @RankCircuits.Cash.Proof.right0 ℝ _ q399 q366 q100 q119 (RankCircuits.Cash.Proof.node q119 q366) q407 (@RankCircuits.Cash.Proof.aj ℝ q10 q119 q366)
     have q409 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q119 q366) (RankCircuits.Cash.Proof.node q101 q402)
     have q410 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q408 (@RankCircuits.Cash.Proof.aj ℝ q10 q101 q402) q409
     have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q94 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ _ q384 1
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ _ _ 5 16 q81))) rfl
     have q413 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q412 q98 (@RankCircuits.Cash.Proof.ajs ℝ q10 q402 q101)
     have q414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 19 q81) rfl
     have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q94 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 _ _ q343 1
       (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ _ _ 5 15 q81))) rfl
     have q416 := RankCircuits.Cash.Proof.preR q94 _ _ _ 1 (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 19 q81)
     have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q416 rfl
     have q418 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q415 q417 (@RankCircuits.Cash.Proof.aj ℝ q10 q350 q120)
     have q419 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q414 q418 (@RankCircuits.Cash.Proof.aj ℝ q10 q119 q366)
     have q420 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q413 q419 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q422 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72) 16 19 _ 3 _ _ (Grains.Proof.nil q8) rfl
     let q423 := RankCircuits.Cash.Proof.pre q8 16 RankCircuits.Cash.Proof.eps
     let q424 := RankCircuits.Cash.Proof.pre q8 19 RankCircuits.Cash.Proof.eps
     have q425 := Grains.Proof.step _ _ _ q70 q71 0 0 _ 192 q423 q424 q422 rfl
     have q426 := Grains.Proof.step _ _ _ q69 (@Grains.Proof.head q94 q2 32 _ (@Grains.Proof.tail _ q94 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 6143 q423 q424 q425 rfl
     let q427 := RankCircuits.Cash.Proof.pre q2 1 q423
     have q428 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head _ q94 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 196575 q427 q424 q426 rfl
     let q429 := RankCircuits.Cash.Proof.pre q94 1 q427
     have q430 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q67 0 0 _ 196575 q429 q424 q428 rfl
     let q431 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q424
     have q432 := Grains.Proof.repay 1000000 196575 13 q429 q424 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q429) q431)
       (Grains.Proof.b_one 1000000 rfl) q430 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q433 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q429) rfl
     have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q424) rfl
     let q436 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q429
     let q437 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q424
     have q438 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q434 q435 (@RankCircuits.Cash.Proof.aj ℝ q10 q436 q437)
     have q439 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q432 q433 q438
     have q440 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72) 15 19 _ 4 _ _ (Grains.Proof.nil q8) rfl
     let q441 := RankCircuits.Cash.Proof.pre q8 15 RankCircuits.Cash.Proof.eps
     have q442 := Grains.Proof.step _ _ _ q70 q71 0 0 _ 256 q441 q424 q440 rfl
     have q443 := Grains.Proof.step _ _ _ q69 (@Grains.Proof.head q94 q2 32 _ (@Grains.Proof.tail _ q94 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 1 0 _ 8191 q441 q424 q442 rfl
     let q444 := RankCircuits.Cash.Proof.pre q2 1 q441
     have q445 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head _ q94 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 262111 q444 q424 q443 rfl
     let q446 := RankCircuits.Cash.Proof.pre q94 1 q444
     have q447 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q67 0 0 _ 262111 q446 q424 q445 rfl
     have q448 := Grains.Proof.repay 1000000 262111 13 q446 q424 (RankCircuits.Cash.Proof.node q431 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q446))
       (Grains.Proof.b_one 1000000 rfl) q447 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q431)
     have q449 := @RankCircuits.Cash.Proof.hpos ℝ q10 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q424) rfl
     have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q446) rfl
     let q452 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q446
     have q453 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q424) q452
     have q454 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q450 q451 q453
     have q455 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q448 q449 q454
     have q456 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q424 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q457 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q424
     have q458 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q456 (@RankCircuits.Cash.Proof.aj ℝ q10 q457 q452)
     have q459 := @RankCircuits.Cash.Proof.aj ℝ q10 q436 (RankCircuits.Cash.Proof.node q457 q452)
     have q460 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q458 q459
     have q461 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q439 q455 q460
     have q462 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q70 q71) (Grains.Proof.head _ _ _ _ q72) 0 19 _ 19 _ _ (Grains.Proof.nil q8) rfl
     have q463 := Grains.Proof.step _ _ _ q70 q71 0 0 _ 1216 RankCircuits.Cash.Proof.eps q424 q462 rfl
     have q464 := Grains.Proof.step _ _ _ q69 (@Grains.Proof.head q94 q2 32 _ (@Grains.Proof.tail _ q94 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 38912 RankCircuits.Cash.Proof.eps q424 q463 rfl
     have q465 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head _ q94 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 1245183 RankCircuits.Cash.Proof.eps q424 q464 rfl
     have q466 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q67 0 0 _ 1245183 q154 q424 q465 rfl
     have q467 := Grains.Proof.repay 1000000 1245183 13 q154 q424 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q154) q431)
       (Grains.Proof.b_one 1000000 rfl) q466 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q431)
     have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q154) rfl
     have q469 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q468 q435 (@RankCircuits.Cash.Proof.aj ℝ q10 q158 q437)
     have q470 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q467 q433 q469
     have q471 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q424 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
     let q472 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q424
     have q473 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q471 (@RankCircuits.Cash.Proof.aj ℝ q10 q472 q452)
     let q474 := RankCircuits.Cash.Proof.node q436 q158
     have q475 := @RankCircuits.Cash.Proof.aj ℝ q10 q474 (RankCircuits.Cash.Proof.node q472 q452)
     have q476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q436 q158) q473 q475
     have q477 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q461 q470 q476
     have q478 := Grains.Proof.pre_pos _ 19 _ q73 Grains.Proof.eps_pos
     have q479 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q478 rfl
     have q480 := @RankCircuits.Cash.Proof.aLeaf ℝ q10 q424 (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
       (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
     have q481 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q480 (@RankCircuits.Cash.Proof.aj ℝ q10 q431 q452)
     have q482 := @RankCircuits.Cash.Proof.aj ℝ q10 q474 (RankCircuits.Cash.Proof.node q431 q452)
     have q483 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q481 q482
     have q484 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q477 q479 q483
     have q485 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q69 q478) rfl
     let q486 := RankCircuits.Cash.Proof.pre q94 1 q424
     let q487 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q486
     let q488 := RankCircuits.Cash.Proof.node q452 q487
     have q489 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q452 q487) (@RankCircuits.Cash.Proof.aj ℝ q10 q431 q488)
     have q490 := @RankCircuits.Cash.Proof.aj ℝ q10 q474 (RankCircuits.Cash.Proof.node q431 q488)
     have q491 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q489 q490
     have q492 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q484 q485 q491
     have q493 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q429 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q494 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q495 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q493 q494 q57
     have q496 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q424 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q497 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q446 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q498 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q486 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q499 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q446) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q486) q452 q487 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q497 q498 q57
     have q500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q496 q499 q57
     have q501 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q495 q500 q57
     let q505 := RankCircuits.Cash.Proof.node q254 q253
     have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q507 := @RankCircuits.Cash.Proof.normNeg ℝ _ (-q371) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q374 q506
     have q508 := @RankCircuits.Cash.Proof.ajs ℝ q10 q376 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
     have q509 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q371|)) q507 q508
     have q510 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q509 (And.left (And.right q372))
     have q511 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q510 q387 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q376 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ q376 _ _ q382 (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q390 rfl
     have q513 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q512 q393 (@RankCircuits.Cash.Proof.aj ℝ q10 q278 q402)
     have q514 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q511 q395 q513
     have q515 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|q4|)) q135 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
       (And.left q139)
     have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q142 rfl
     have q517 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q516 q146 (@RankCircuits.Cash.Proof.ajs ℝ q10 q287 q329)
     have q518 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q515 q149 q517
     have q519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q38) rfl
     have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q36) rfl
     have q521 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q519 q520 (@RankCircuits.Cash.Proof.aj ℝ q10 q251 q250)
     have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q48) rfl
     have q523 := @RankCircuits.Cash.Proof.mulL ℝ _ q254 q253 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q254 q253 q505 q521 q522 (@RankCircuits.Cash.Proof.aj ℝ q10 q254 q253)
     have q524 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL d.S _ _ _ 1 q183) rfl
     have q525 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ q153 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q3 q30 q153 q186 1 q183)) rfl
     let q526 := RankCircuits.Cash.Proof.node q241 q242
     have q527 := @RankCircuits.Cash.Proof.mulL ℝ _ q251 q250 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153) q242 q241 q526 q524 q525 (@RankCircuits.Cash.Proof.ajs ℝ q10 q242 q241)
     have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ q153 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q4 q30 q153 q186 1 q183)) rfl
     have q529 := @RankCircuits.Cash.Proof.mulL ℝ _ q254 q253 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153) q526 q262 (RankCircuits.Cash.Proof.node q526 q262) q527 q528 (@RankCircuits.Cash.Proof.aj ℝ q10 q526 q262)
     have q530 := @RankCircuits.Cash.Proof.ajs ℝ q10 q505 (RankCircuits.Cash.Proof.node q526 q262)
     have q531 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q523 q529 q530
     let q532 := RankCircuits.Cash.Proof.node q51 q262
     have q533 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q262) (@RankCircuits.Cash.Proof.aj ℝ q10 q526 q532)
     let q534 := RankCircuits.Cash.Proof.node q201 q250
     have q535 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q201 q250) (@RankCircuits.Cash.Proof.aj ℝ q10 q251 q534)
     let q536 := RankCircuits.Cash.Proof.node q251 q534
     have q537 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q535 (@RankCircuits.Cash.Proof.aj ℝ q10 q536 q253)
     have q538 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q526 q532) (RankCircuits.Cash.Proof.node q536 q253)
     have q539 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q533 q537 q538
     have q540 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q211 q531 q539
     have q542 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q236 rfl
     have q543 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q186 q12 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q3 q186 _ q186 1
       (@RankCircuits.Cash.Proof.epsR ℝ q10 q186))) rfl
     have q544 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q239 rfl
     have q545 := @RankCircuits.Cash.Proof.mulR ℝ _ q229 q230 q219 q190 q188 q193 q543 q544 (@RankCircuits.Cash.Proof.aj ℝ q10 q190 q188)
     have q546 := @RankCircuits.Cash.Proof.mulR ℝ _ q232 (RankCircuits.Cash.Proof.node q229 q230) q219 q195 q193 (RankCircuits.Cash.Proof.node q193 q195) q542 q545 (@RankCircuits.Cash.Proof.ajs ℝ q10 q195 q193)
     have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q23) rfl
     have q548 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q227) rfl
     have q549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q10 q26) rfl
     let q550 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q227
     have q551 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q548 q549 (@RankCircuits.Cash.Proof.aj ℝ q10 q550 q77)
     let q552 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q23
     have q553 := @RankCircuits.Cash.Proof.aj ℝ q10 q552 (RankCircuits.Cash.Proof.node q550 q77)
     have q554 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q547 q551 q553
     let q555 := RankCircuits.Cash.Proof.node q552 q190
     have q556 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q552 q190) (@RankCircuits.Cash.Proof.aj ℝ q10 q555 q188)
     let q557 := RankCircuits.Cash.Proof.node q195 q77
     have q558 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q77 q195) (@RankCircuits.Cash.Proof.aj ℝ q10 q550 q557)
     have q559 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q555 q188) (RankCircuits.Cash.Proof.node q550 q557)
     have q560 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q556 q558 q559
     have q561 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q554 q546 q560
     have q562 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q30 q19 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q4 q30 _ q30 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q30))) rfl
     have q563 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q30 q12 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q3 q30 _ q30 1 (@RankCircuits.Cash.Proof.epsR ℝ q10 q30))) rfl
     have q564 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q248 rfl
     have q565 := @RankCircuits.Cash.Proof.mulR ℝ _ q229 q230 q218 q37 q39 q47 q563 q564 (@RankCircuits.Cash.Proof.ajs ℝ q10 q37 q39)
     have q566 := @RankCircuits.Cash.Proof.mulR ℝ _ q232 (RankCircuits.Cash.Proof.node q229 q230) q218 q49 q47 q50 q562 q565 (@RankCircuits.Cash.Proof.ajs ℝ q10 q49 q47)
     have q567 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q561 q566 (@RankCircuits.Cash.Proof.aj ℝ _ _ q50)
     have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q569 := @RankCircuits.Cash.Proof.right1 ℝ _ q552 q190 q241 RankCircuits.Cash.Proof.z q552 q568 (@RankCircuits.Cash.Proof.azr ℝ q10 q552)
     have q570 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q571 := @RankCircuits.Cash.Proof.both ℝ _ q241 q242 q555 q188 q552 RankCircuits.Cash.Proof.z q552 q569 q570 (@RankCircuits.Cash.Proof.azr ℝ q10 q552)
     have q572 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q194 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q573 := @RankCircuits.Cash.Proof.right0 ℝ _ q195 q77 q262 RankCircuits.Cash.Proof.z q77 q572 (@RankCircuits.Cash.Proof.azl ℝ q10 q77)
     let q574 := RankCircuits.Cash.Proof.node q51 q550
     have q575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q550) q573 (@RankCircuits.Cash.Proof.aj ℝ q10 q574 q77)
     have q576 := @RankCircuits.Cash.Proof.aj ℝ q10 q552 (RankCircuits.Cash.Proof.node q574 q77)
     have q577 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q571 q575 q576
     have q578 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q579 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q580 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q579 (@RankCircuits.Cash.Proof.azr ℝ q10 q201)
     have q581 := @RankCircuits.Cash.Proof.both ℝ _ q251 q534 q39 q37 RankCircuits.Cash.Proof.z q201 q201 q578 q580 (@RankCircuits.Cash.Proof.azl ℝ q10 q201)
     have q582 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q48 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q583 := @RankCircuits.Cash.Proof.both ℝ _ q536 q253 q47 q49 q201 RankCircuits.Cash.Proof.z q201 q581 q582 (@RankCircuits.Cash.Proof.azr ℝ q10 q201)
     have q584 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q577 q583 (@RankCircuits.Cash.Proof.aj ℝ _ _ q201)
     have q586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q284 rfl
     have q587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q274 rfl
     let q588 := RankCircuits.Cash.Proof.node q305 q276
     have q589 := @RankCircuits.Cash.Proof.mulL ℝ _ q51 q550 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154) q276 q305 q588 q273 q587 (@RankCircuits.Cash.Proof.ajs ℝ q10 q276 q305)
     have q590 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q589 q96 (@RankCircuits.Cash.Proof.aj ℝ q10 q588 q100)
     let q591 := RankCircuits.Cash.Proof.node q588 q100
     have q592 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q586 q590 (@RankCircuits.Cash.Proof.ajs ℝ q10 q311 q591)
     have q593 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q592 q291 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q277) rfl
     have q597 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q126) rfl
     have q598 := @RankCircuits.Cash.Proof.mulL ℝ _ q305 q276 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q305 q276 q588 q596 q597 (@RankCircuits.Cash.Proof.aj ℝ q10 q305 q276)
     have q599 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q99) rfl
     have q600 := @RankCircuits.Cash.Proof.mulL ℝ _ q588 q100 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q588 q100 q591 q598 q599 (@RankCircuits.Cash.Proof.aj ℝ q10 q588 q100)
     have q601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q10 q286) rfl
     have q602 := @RankCircuits.Cash.Proof.mulL ℝ _ q51 q311 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q51 q311 (RankCircuits.Cash.Proof.node q51 q311) q208 q601 (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q311)
     have q603 := @RankCircuits.Cash.Proof.aj ℝ q10 q591 (RankCircuits.Cash.Proof.node q51 q311)
     have q604 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q600 q602 q603
     have q605 := @RankCircuits.Cash.Proof.cLeaf ℝ q10 q286 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q606 := @RankCircuits.Cash.Proof.right1 ℝ _ q51 q311 q287 RankCircuits.Cash.Proof.z q51 q605 (@RankCircuits.Cash.Proof.azr ℝ q10 q51)
     let q607 := RankCircuits.Cash.Proof.node q305 q329
     have q608 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q10 q329 q305) (@RankCircuits.Cash.Proof.aj ℝ q10 q607 q276)
     let q609 := RankCircuits.Cash.Proof.node q607 q276
     have q610 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q608 (@RankCircuits.Cash.Proof.aj ℝ q10 q609 q100)
     have q611 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q609 q100) q51
     have q612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q610 q606 q611
     have q614 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q607 q276 _ q305 q588 (@RankCircuits.Cash.Proof.left1 ℝ _ q305 q329 _ _ q305 q354 (@RankCircuits.Cash.Proof.azr ℝ _ q305))
       (@RankCircuits.Cash.Proof.aj ℝ q10 q305 q276)) (@RankCircuits.Cash.Proof.aj ℝ q10 q588 q100)
     have q615 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q614 (@RankCircuits.Cash.Proof.aj ℝ q10 q51 q350) (@RankCircuits.Cash.Proof.aj ℝ _ q591 _)
     let q617 := RankCircuits.Cash.Proof.node q305 q119
     have q618 := @RankCircuits.Cash.Proof.right1 ℝ _ q305 q276 (RankCircuits.Cash.Proof.node q119 q127) q119 q617 q362 (@RankCircuits.Cash.Proof.aj ℝ q10 q305 q119)
     have q619 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q618 (@RankCircuits.Cash.Proof.aj ℝ q10 q617 q100)
     have q620 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q617 q100) q366
     have q621 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q619 q367 q620
     have q623 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q397 (@RankCircuits.Cash.Proof.azl ℝ q10 q119)
     let q624 := RankCircuits.Cash.Proof.node q119 q100
     have q625 := @RankCircuits.Cash.Proof.right0 ℝ _ q617 q100 q278 q119 q624 q623 (@RankCircuits.Cash.Proof.aj ℝ q10 q119 q100)
     have q626 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q625 (@RankCircuits.Cash.Proof.aj ℝ q10 q624 q366)
     have q627 := @RankCircuits.Cash.Proof.aj ℝ q10 (RankCircuits.Cash.Proof.node q624 q366) q402
     have q628 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q626 q627
     have q630 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q230 _ (@RankCircuits.Cash.Proof.normAtom ℝ q10 (|d.S|)) q28 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q230))
       (And.left q75)
     have q631 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q630 q91 (@RankCircuits.Cash.Proof.left1 ℝ _ q230 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.azr ℝ _ _))
       (@RankCircuits.Cash.Proof.aj ℝ _ q230 _))
     have q632 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q631 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) (@RankCircuits.Cash.Proof.mulL ℝ _ q230 _ _ q282 q101 _ q280 q98
       (@RankCircuits.Cash.Proof.aj ℝ _ q282 q101))
     have q638 := fun (q1 : (¬q7 ≤ q8 ^ 24 :)) => have q115 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q114 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q132 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q115 q131 q129 :); have q503 := (fun (q66 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q51 q50)) =>
       have q213 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q66 (Grains.Proof.of_neg_false _ _ q177 q174) q212 :); have q272 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q213
       (RankCircuits.Cash.Proof.heqMul _ _ _ q224 q256) q271 :); have q295 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q272 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) q294 :);
       have q301 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q295 (RankCircuits.Cash.Proof.heqMul _ _ _ q167 q300) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q51 _ _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q288 q287 q51 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q287 q51) (@RankCircuits.Cash.Proof.aj ℝ _ q288 _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q292 _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q325 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q301 q314) q324 :);
       have q336 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q150 q325 q335 :); have q360 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q336 q353 q359 :);
       have q370 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q132 q360 q369 :);
       have q405 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q370 q396 q404 :);
       have q411 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q103 q405 q410 :); have q421 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
       (⟨1, 0, 0⟩) _ q74 rfl) q411 q420 :); have q502 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q421 q492 q501 :); (RankCircuits.Cash.Proof.hfalse q502 :) :); have q636 := (fun
       (q504 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q51 q505)) => have q541 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q504 (Grains.Proof.of_neg_false _ _ q177 q174) q540 :);
       have q585 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q541 (RankCircuits.Cash.Proof.heqMul _ _ _ q224 q567) q584 :); have q594 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q585
       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) q593 :); have q595 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q594 (RankCircuits.Cash.Proof.heqMul _ _ _ q167 q300)
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ q51 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q591 q311 q51 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q311 q51) (@RankCircuits.Cash.Proof.aj ℝ _ q591 _))
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q292 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q613 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q518
       (RankCircuits.Cash.Proof.heqMul _ _ _ q595 q604) q612 :); have q616 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q613 q353 q615 :);
       have q622 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q132 q616 q621 :);
       have q629 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q514 q622 q628 :);
       have q633 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q629 q632 (@RankCircuits.Cash.Proof.both ℝ _ _ q402 q282 q101 _ _ _
       (@RankCircuits.Cash.Proof.left0 ℝ _ q624 q366 q282 q119 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q119 q100 q282 _ q119 q406 (@RankCircuits.Cash.Proof.azr ℝ q10 q119)) (@RankCircuits.Cash.Proof.aj ℝ q10 q119 q366))
       (@RankCircuits.Cash.Proof.ajs ℝ q10 q402 q101) q409) :); have q634 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q74 rfl) q633 q420 :);
       have q635 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q634 q492 q501 :); (RankCircuits.Cash.Proof.hfalse q635 :) :); (Or.elim (Or.imp q54 q64 (And.right (And.right q65))) q503 q636 :)
     exact Classical.byContradiction q638)

end Blanket

theorem Cap.bound {h : P.Heights} (cap : P.Cap h) {l} (g : P.GoodLot l) :
    l.total h ≤ (P.s.M : ℝ)^4 := by
  refine (SlotList.total_bound (r := (P.s.M : ℝ)^2) ?_).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 : ℝ := Nat.cast P.s.M
                                                                   have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                   have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                                   have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                   have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                   have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                   have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                   have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                                   have q10 := Grains.Proof.pre_pos _ 1 _ q9 Grains.Proof.eps_pos
                                                                   have q11 := Grains.Proof.pre_pos _ 2 _ q9 Grains.Proof.eps_pos
                                                                   let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                   have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Nat.cast (SlotList.size l))
                                                                   have q14 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                                                                   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q14) rfl
                                                                   have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q15
                                                                   have q17 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps)
                                                                   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 2 q17) rfl
                                                                   have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q13 q16 q18
                                                                   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 2 _ _ q16 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                     (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 2 q14) rfl)) q20
                                                                   have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q21 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q14) rfl
                                                                   have q25 := @RankCircuits.Cash.Proof.epsL ℝ q12 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps)
                                                                   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 2 q25) rfl
                                                                   have q27 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 (RankCircuits.Cash.Proof.pre (Nat.cast
                                                                     (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps))
                                                                   have q28 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q26 q24 q27
                                                                   have q30 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size l) P.s.M (And.left g)
                                                                   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   let q32 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                   have q33 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                                                     (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps))
                                                                   have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q31) q33
                                                                   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q32) rfl
                                                                   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q14) rfl
                                                                   have q38 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q36 q37 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                   have q40 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 1 _ 1 _ _ (Grains.Proof.nil q2) rfl
                                                                   have q41 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 64 RankCircuits.Cash.Proof.eps q32 q40 rfl
                                                                   have q42 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                     (Scale.grain P.s))))) 0 0 _ 2048 RankCircuits.Cash.Proof.eps q32 q41 rfl
                                                                   have q43 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                     (Scale.grain P.s)))) 0 0 _ 65536 RankCircuits.Cash.Proof.eps q32 q42 rfl
                                                                   have q44 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 65536 RankCircuits.Cash.Proof.eps q32 q43 rfl
                                                                   have q45 := Grains.Proof.repay 1000000 65536 13 RankCircuits.Cash.Proof.eps q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32))
                                                                     (Grains.Proof.b_one 1000000 rfl) q44 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                   have q46 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q14 rfl
                                                                   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q32) rfl
                                                                   have q49 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                     ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32)
                                                                   have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49
                                                                   have q51 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 q46 q50
                                                                   have q52 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q10 rfl
                                                                   have q53 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q32 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                     (⟨1, 0, 0⟩) rfl
                                                                   have q54 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
                                                                   have q55 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q51 q52 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q53 q54)
                                                                   have q57 := fun (q1 : (¬Nat.cast (SlotList.size l) * q2 ^ 2 ≤ q2 ^ 4 :)) => have q23 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q22
                                                                     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q29 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q23 q28 :);
                                                                     have q35 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 (RankCircuits.Cash.Proof.certify _ _ _ _ q34 q30) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                     have q39 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) q35 q38 :);
                                                                     have q56 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q55 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                     (RankCircuits.Cash.Proof.hfalse q56 :)
                                                                   exact Classical.byContradiction q57))
  intro i; exact (cap.le _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : ℝ := Nat.cast P.s.G
                                       let q3 : ℝ := Nat.cast P.s.M
                                       have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                       have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                                       have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                       have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                       have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
                                       have q11 := Grains.Proof.pre_pos _ 1 _ q10 Grains.Proof.eps_pos
                                       let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       have q13 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                                       have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q13) rfl
                                       have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q14
                                       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q13) rfl
                                       have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q16
                                       have q18 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Shape.vol (Catalog.Tok.shape (l.slot i)))
                                       have q19 := @RankCircuits.Cash.Proof.epsL ℝ q12 (RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape (l.slot i))) 1 RankCircuits.Cash.Proof.eps)
                                       have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 3 q19) (@Eq.refl Bool true)
                                       have q21 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q17 q18 q20
                                       have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q13) rfl
                                       have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q23
                                       have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q22) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                       have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape (l.slot i))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q28 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                       have q29 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape
                                         (l.slot i))) 1 RankCircuits.Cash.Proof.eps))
                                       have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q27) q29
                                       have q31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q30 (Good.vol (And.right g i))
                                       have q32 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q7 q8) Grains.Proof.eps_pos
                                       have q33 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape (l.slot i))) 1 RankCircuits.Cash.Proof.eps)
                                       have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 3 q33) (@Eq.refl Bool true)
                                       have q35 := RankCircuits.Cash.Proof.preR q2 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q12 q28)
                                       have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                       have q37 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 (RankCircuits.Cash.Proof.pre (Shape.vol (Catalog.Tok.shape
                                         (l.slot i))) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 q28))
                                       have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q34 q36 q37
                                       have q39 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q38
                                       have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q13) rfl
                                       have q42 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q36 q41 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q44 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
                                       have q45 := Grains.Proof.step _ _ _ q7 q8 3 0 _ 61 RankCircuits.Cash.Proof.eps q28 q44 rfl
                                       let q46 := RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps
                                       have q47 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1952 q46 q28 q45 rfl
                                       have q48 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 62464 q46 q28 q47 rfl
                                       have q49 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 62464 q46 q28 q48 rfl
                                       have q50 := Grains.Proof.repay 1000000 62464 13 q46 q28 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28)) (Grains.Proof.b_one 1000000 rfl) q49 rfl
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q51 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                       have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q46) rfl
                                       have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q28) rfl
                                       have q54 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q28)
                                       have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q54
                                       have q56 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q50 q51 q55
                                       have q57 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q11 rfl
                                       have q58 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q28 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                       have q59 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
                                       have q60 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q56 q57 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q58 q59)
                                       have q62 := fun (q1 : (¬q2 ^ 3 * Shape.vol (Catalog.Tok.shape (l.slot i)) ≤ q3 ^ 2 :)) => have q26 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q25
                                         (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q40 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q26 q39 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                         have q43 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q40 q42 :);
                                         have q61 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 q60 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _
                                         (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q61 :)
                                       exact Classical.byContradiction q62))

namespace Trade

/-- Excess payoff over debit and slack. -/
def excess (p : P.Table) (h : P.Heights) (t : P.Trade) :=
  t.payoff p - t.debt h - P.s.slack t.vol

theorem honest {p : P.Table} {h : P.Heights} {t : P.Trade} :
    t.Honest p h ↔ t.excess p h ≤ 0 := by
  unfold Honest excess debt; constructor <;> intro e <;> (first
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := SlotList.total (output t) h
                                                             let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (payoff p t)
                                                             have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (SlotList.total (input t) h)
                                                             have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (payout t)
                                                             have q7 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                                                             have q8 := RankCircuits.Cash.Proof.preL (payout t) _ _ _ 1 q7
                                                             have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                                             have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q9
                                                             let q11 := RankCircuits.Cash.Proof.pre (payout t) 1 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                                                             have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q12) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             let q14 := RankCircuits.Cash.Proof.pre (SlotList.total (input t) h) 1 RankCircuits.Cash.Proof.eps
                                                             have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q17 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                             let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                             let q19 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                             have q20 := @RankCircuits.Cash.Proof.both ℝ _ q18 q19 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (RankCircuits.Cash.Proof.leaf
                                                               ⟨1, 0, 0⟩ q11) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q15 q16 q17
                                                             have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q20) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             let q22 : ℝ := Nat.cast P.s.M
                                                             let q23 : ℝ := Nat.cast P.s.G
                                                             have q24 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (vol t) q23
                                                             let q25 := RankCircuits.Cash.Proof.pre q23⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                             have q26 := RankCircuits.Cash.Proof.preL (vol t) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q25)
                                                             have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                             have q28 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (vol t)) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q23⁻¹)) q27
                                                             have q29 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q22⁻¹)) (Eq.trans q24 q28) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                             let q30 := RankCircuits.Cash.Proof.pre q22⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                             have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             let q32 := RankCircuits.Cash.Proof.pre (vol t) 1 q25
                                                             have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q31 q17
                                                             have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 (RankCircuits.Cash.Proof.normNeg _ _ _ q29 q34) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                               (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                             have q36 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q17
                                                             have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q35 q36 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                                             have q39 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                             have q40 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q39
                                                             have q41 := Grains.Proof.lower _ _ _ q40 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                             have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                             have q43 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                             have q44 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q42 q43) Grains.Proof.eps_pos
                                                             let q45 := RankCircuits.Cash.Proof.pre (payoff p t) 1 RankCircuits.Cash.Proof.eps
                                                             have q46 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q45)
                                                             have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                                             have q48 := @RankCircuits.Cash.Proof.preR ℝ _ q23 q32 RankCircuits.Cash.Proof.eps q32 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q32)
                                                             have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q48 (@Eq.refl Bool true)
                                                             let q50 := RankCircuits.Cash.Proof.pre q23 1 q45
                                                             let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                                                             let q52 := RankCircuits.Cash.Proof.pre q23 1 q32
                                                             let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                                             have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q49 (@RankCircuits.Cash.Proof.ajs ℝ q3 q51 q53)
                                                             have q55 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q30)
                                                             have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
                                                             let q57 := RankCircuits.Cash.Proof.pre q23 1 q30
                                                             let q58 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57
                                                             have q59 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q53 q51) q58
                                                             have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q56 q59
                                                             have q61 := RankCircuits.Cash.Proof.preR q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q14)
                                                             have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 rfl
                                                             have q63 := @RankCircuits.Cash.Proof.preR ℝ _ q23 q11 RankCircuits.Cash.Proof.eps q11 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q11)
                                                             have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
                                                             let q65 := RankCircuits.Cash.Proof.pre q23 1 q14
                                                             let q66 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                                                             let q67 := RankCircuits.Cash.Proof.pre q23 1 q11
                                                             let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                                             have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q64 (@RankCircuits.Cash.Proof.aj ℝ q3 q66 q68)
                                                             have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q69 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                             let q72 := RankCircuits.Cash.Proof.pre (vol t) 1 RankCircuits.Cash.Proof.eps
                                                             have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q72) rfl
                                                             have q74 := RankCircuits.Cash.Proof.preR (vol t) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q25)
                                                             have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q74) (@Eq.refl Bool true)
                                                             have q76 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q75 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             have q77 := RankCircuits.Cash.Proof.preL q23 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q25)
                                                             have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                                                             have q79 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q23 1 q25)) (RankCircuits.Cash.Proof.leaf
                                                               ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                             have q80 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q23) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q23⁻¹)) (Grains.Proof.pos
                                                               (⟨1, 0, 0⟩) _ q44 rfl) q78 q79
                                                             have q81 := @RankCircuits.Cash.Proof.ajs ℝ q3 q68 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                                                             let q82 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q72) q68
                                                             have q83 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.aj ℝ q3 q66 q82)
                                                             have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                                                             have q86 := @RankCircuits.Cash.Proof.left0 ℝ _ q53 q51 q85 RankCircuits.Cash.Proof.z q51 q84 (@RankCircuits.Cash.Proof.azl ℝ q3 q51)
                                                             have q87 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.aj ℝ q3 q51 q58)
                                                             have q88 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q66 q82) (RankCircuits.Cash.Proof.node q51 q58)
                                                             have q89 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q87 q88
                                                             have q91 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                             have q92 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q42 q43) (Grains.Proof.head _ _ _ _ q91)
                                                             have q93 := Grains.Proof.pre_pos _ 1 _ q92 Grains.Proof.eps_pos
                                                             have q94 := RankCircuits.Cash.Proof.preR q22 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q72)
                                                             have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
                                                             have q96 := RankCircuits.Cash.Proof.preR q22 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q11)
                                                             have q97 := @RankCircuits.Cash.Proof.preL ℝ _ q23 q11 (RankCircuits.Cash.Proof.pre q22 1 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q22 1 q11) 1 q96
                                                             have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 (@Eq.refl Bool true)
                                                             let q99 := RankCircuits.Cash.Proof.pre q22 1 q72
                                                             let q100 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                                             let q101 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q22 1 q11)
                                                             let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                                                             have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q98 (@RankCircuits.Cash.Proof.ajs ℝ q3 q100 q102)
                                                             have q104 := RankCircuits.Cash.Proof.preR q22 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q14)
                                                             have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q104) (@Eq.refl Bool true)
                                                             let q106 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q22 1 q14)
                                                             have q107 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q106) (RankCircuits.Cash.Proof.node q102 q100)
                                                             have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q103 q107
                                                             have q109 := RankCircuits.Cash.Proof.preR q22 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q45)
                                                             have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q109) (@Eq.refl Bool true)
                                                             have q111 := RankCircuits.Cash.Proof.preR q22 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q30)
                                                             have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q111) (@Eq.refl Bool true)
                                                             let q113 := RankCircuits.Cash.Proof.pre q23 1 (RankCircuits.Cash.Proof.pre q22 1 q45)
                                                             let q114 := RankCircuits.Cash.Proof.pre q22 1 q30
                                                             let q115 := RankCircuits.Cash.Proof.pre q23 1 q114
                                                             let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115
                                                             have q117 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q113) q116
                                                             have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q112 q117
                                                             have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q118 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                             have q121 := RankCircuits.Cash.Proof.preL q22 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q30)
                                                             have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
                                                             have q123 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                             have q124 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q22) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q22⁻¹)) (Grains.Proof.pos
                                                               (⟨1, 0, 0⟩) _ q93 rfl) q122 q123
                                                             let q125 := RankCircuits.Cash.Proof.pre q23 1 RankCircuits.Cash.Proof.eps
                                                             have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q125) rfl
                                                             have q127 := @RankCircuits.Cash.Proof.preR ℝ _ q23 q114 RankCircuits.Cash.Proof.eps q114 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q114)
                                                             have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 (@Eq.refl Bool true)
                                                             let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115
                                                             have q130 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125) q129
                                                             have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q128 q130
                                                             have q133 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q5 q29 (@RankCircuits.Cash.Proof.ajs ℝ _ q18 _)
                                                             have q134 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q10 q4 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                             have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q12 q17
                                                             let q137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                                             have q138 := @RankCircuits.Cash.Proof.ajs ℝ q3 q137 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                                                             let q139 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45) q137
                                                             let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                                             have q141 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q138 (@RankCircuits.Cash.Proof.aj ℝ q3 q139 q140)
                                                             have q142 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q139 q140) (RankCircuits.Cash.Proof.node q18 q19)
                                                             have q143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 (@RankCircuits.Cash.Proof.aj ℝ q3 q18 q19) q142
                                                             have q144 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q133 (RankCircuits.Cash.Proof.normNeg _ _ _ q134 q136) q143
                                                             have q145 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q144 e
                                                             have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                                             have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
                                                             have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                             let q149 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                                             have q150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@RankCircuits.Cash.Proof.ajs ℝ q3 q149 q85)
                                                             let q151 := RankCircuits.Cash.Proof.node q85 q149
                                                             let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                                                             have q153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q146 (@RankCircuits.Cash.Proof.aj ℝ q3 q151 q152)
                                                             have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                                             have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 rfl
                                                             let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                                                             let q157 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67
                                                             have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q155 (@RankCircuits.Cash.Proof.aj ℝ q3 q156 q157)
                                                             have q159 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.node q151 q152) (RankCircuits.Cash.Proof.node q156 q157)
                                                             have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q158 q159
                                                             have q161 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q145 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q160
                                                             let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                                                             let q163 := RankCircuits.Cash.Proof.node q162 q157
                                                             have q164 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q157 q162) (@RankCircuits.Cash.Proof.aj ℝ q3 q156 q163)
                                                             have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q166 := @RankCircuits.Cash.Proof.left0 ℝ _ q85 q149 q53 RankCircuits.Cash.Proof.z q149 q165 (@RankCircuits.Cash.Proof.azl ℝ q3 q149)
                                                             have q167 := @RankCircuits.Cash.Proof.left0 ℝ _ q151 q152 q53 q149 (RankCircuits.Cash.Proof.node q149 q152) q166 (@RankCircuits.Cash.Proof.aj ℝ q3 q149 q152)
                                                             have q168 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q156 q163) (RankCircuits.Cash.Proof.node q149 q152)
                                                             have q169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q164 q167 q168
                                                             have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q72) rfl
                                                             have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q74) rfl
                                                             have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ q3 q162 q53)
                                                             have q173 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q161 (RankCircuits.Cash.Proof.heqMul _ _ _ q80 q172) q169
                                                             have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q104) rfl
                                                             have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                             have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
                                                             let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                                             let q178 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q101
                                                             have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@RankCircuits.Cash.Proof.ajs ℝ q3 q177 q178)
                                                             let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q106
                                                             let q181 := RankCircuits.Cash.Proof.node q178 q177
                                                             have q182 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q179 (@RankCircuits.Cash.Proof.ajs ℝ q3 q180 q181)
                                                             have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q109) rfl
                                                             have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q23 _ _ _ 1 q111) rfl
                                                             let q185 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113
                                                             have q186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q184 (@RankCircuits.Cash.Proof.aj ℝ q3 q185 q129)
                                                             have q187 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.node q181 q180) (RankCircuits.Cash.Proof.node q185 q129)
                                                             have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q182 q186 q187
                                                             have q189 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q173 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) q188
                                                             have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q125) rfl
                                                             have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q127 rfl
                                                             let q192 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q125
                                                             have q193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@RankCircuits.Cash.Proof.ajs ℝ q3 q192 q116)
                                                             have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q195 := @RankCircuits.Cash.Proof.left1 ℝ _ q185 q129 q116 RankCircuits.Cash.Proof.z q185 q194 (@RankCircuits.Cash.Proof.azr ℝ q3 q185)
                                                             let q196 := RankCircuits.Cash.Proof.node q192 q180
                                                             have q197 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q180 q192) (@RankCircuits.Cash.Proof.aj ℝ q3 q181 q196)
                                                             have q198 := @RankCircuits.Cash.Proof.aj ℝ q3 q185 (RankCircuits.Cash.Proof.node q181 q196)
                                                             have q199 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q195 q197 q198
                                                             have q200 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q189 (RankCircuits.Cash.Proof.heqMul _ _ _ q124 q193) q199
                                                             have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q204 := @RankCircuits.Cash.Proof.both ℝ _ q102 q100 q178 q177 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q202 q203 q17
                                                             have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q206 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q207 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125) (RankCircuits.Cash.Proof.leaf
                                                               ⟨0, 1, 0⟩ q106) q192 q180 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q205 q206 q17
                                                             have q208 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q204 q207 q17
                                                             have q209 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q201 q208 q17
                                                             have q211 := fun (q1 : ¬payoff p t - (SlotList.total (input t) h - payout t * q2) - Scale.slack P.s (vol t) ≤ 0) =>
                                                               have q38 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                               have q71 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q70 :);
                                                               have q90 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q71 (RankCircuits.Cash.Proof.heqMul _ _ _ q80 q76) q89 :);
                                                               have q120 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q90 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q93 rfl) q119 :);
                                                               have q132 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q120 (RankCircuits.Cash.Proof.heqMul _ _ _ q124 q131)
                                                               (@RankCircuits.Cash.Proof.both ℝ _ _ _ q129 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ q116 q129 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q115 _ _ (@Eq.refl Bool true))
                                                               (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q210 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q132 q200 q209 :);
                                                               (RankCircuits.Cash.Proof.hfalse q210 :)
                                                             exact Classical.byContradiction q211)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := SlotList.total (output t) h
                                                             let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (payout t)
                                                             have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                                                             have q6 := RankCircuits.Cash.Proof.preL (payout t) _ _ _ 1 q5
                                                             have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                                             have q8 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q7
                                                             have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (payoff p t)
                                                             have q10 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q8 q9 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (SlotList.total (input t) h)
                                                             let q12 : ℝ := Nat.cast P.s.M
                                                             let q13 : ℝ := Nat.cast P.s.G
                                                             have q14 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (vol t) q13
                                                             let q15 := RankCircuits.Cash.Proof.pre q13⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                             have q16 := RankCircuits.Cash.Proof.preL (vol t) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q15)
                                                             have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                             have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (vol t)) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q13⁻¹)) q17
                                                             have q19 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q12⁻¹)) (Eq.trans q14 q18) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             have q20 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q11 q19 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             let q21 := RankCircuits.Cash.Proof.pre (SlotList.total (input t) h) 1 RankCircuits.Cash.Proof.eps
                                                             have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q23 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                             let q24 := RankCircuits.Cash.Proof.pre q12⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                             have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             let q26 := RankCircuits.Cash.Proof.pre (vol t) 1 q15
                                                             have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q27 q23
                                                             have q29 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q28 q23
                                                             have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q29) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                               (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                             have q32 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                             have q33 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q32
                                                             have q34 := Grains.Proof.lower _ _ _ q33 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                             have q35 := Grains.Proof.lower _ _ _ q34 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                             have q36 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                             have q37 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q35 q36) Grains.Proof.eps_pos
                                                             have q38 := RankCircuits.Cash.Proof.preR q13 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q21)
                                                             have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
                                                             let q40 := RankCircuits.Cash.Proof.pre (payout t) 1 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                                                             have q41 := RankCircuits.Cash.Proof.preR q13 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q40)
                                                             have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 (@Eq.refl Bool true)
                                                             let q43 := RankCircuits.Cash.Proof.pre q13 1 q21
                                                             let q44 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                                                             let q45 := RankCircuits.Cash.Proof.pre q13 1 q40
                                                             let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                                                             have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q42 (@RankCircuits.Cash.Proof.aj ℝ q3 q44 q46)
                                                             let q48 := RankCircuits.Cash.Proof.pre (payoff p t) 1 RankCircuits.Cash.Proof.eps
                                                             have q49 := RankCircuits.Cash.Proof.preR q13 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q48)
                                                             have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                                             let q51 := RankCircuits.Cash.Proof.node q44 q46
                                                             let q52 := RankCircuits.Cash.Proof.pre q13 1 q48
                                                             let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                                                             have q54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q50 (@RankCircuits.Cash.Proof.aj ℝ q3 q51 q53)
                                                             have q55 := RankCircuits.Cash.Proof.preR q13 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q24)
                                                             have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
                                                             have q57 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q26 RankCircuits.Cash.Proof.eps q26 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q26)
                                                             have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q57 (@Eq.refl Bool true)
                                                             let q59 := RankCircuits.Cash.Proof.pre q13 1 q24
                                                             let q60 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                                             let q61 := RankCircuits.Cash.Proof.pre q13 1 q26
                                                             let q62 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61
                                                             have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q58 (@RankCircuits.Cash.Proof.aj ℝ q3 q60 q62)
                                                             have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q63 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                             let q66 := RankCircuits.Cash.Proof.pre (vol t) 1 RankCircuits.Cash.Proof.eps
                                                             have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q66) rfl
                                                             have q68 := RankCircuits.Cash.Proof.preR (vol t) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q15)
                                                             have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q13 _ _ _ 1 q68) (@Eq.refl Bool true)
                                                             have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                             have q71 := RankCircuits.Cash.Proof.preL q13 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q15)
                                                             have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                                             have q73 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q13 1 q15)) (RankCircuits.Cash.Proof.leaf
                                                               ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                             have q74 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q13) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q13⁻¹)) (Grains.Proof.pos
                                                               (⟨1, 0, 0⟩) _ q37 rfl) q72 q73
                                                             have q75 := @RankCircuits.Cash.Proof.aj ℝ q3 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
                                                             have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                                             have q78 := @RankCircuits.Cash.Proof.left1 ℝ _ q60 q62 q77 RankCircuits.Cash.Proof.z q60 q76 (@RankCircuits.Cash.Proof.azr ℝ q3 q60)
                                                             have q79 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66)) (RankCircuits.Cash.Proof.node q51 q53)
                                                             have q80 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q78 q75) q79
                                                             have q82 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                             have q83 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q35 q36) (Grains.Proof.head _ _ _ _ q82)
                                                             have q84 := Grains.Proof.pre_pos _ 1 _ q83 Grains.Proof.eps_pos
                                                             have q85 := RankCircuits.Cash.Proof.preR q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q24)
                                                             have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q13 _ _ _ 1 q85) (@Eq.refl Bool true)
                                                             have q87 := RankCircuits.Cash.Proof.preR q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q66)
                                                             have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 rfl
                                                             let q89 := RankCircuits.Cash.Proof.pre q12 1 q24
                                                             let q90 := RankCircuits.Cash.Proof.pre q13 1 q89
                                                             let q91 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90
                                                             let q92 := RankCircuits.Cash.Proof.pre q12 1 q66
                                                             let q93 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q92
                                                             have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@RankCircuits.Cash.Proof.ajs ℝ q3 q91 q93)
                                                             have q95 := RankCircuits.Cash.Proof.preR q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q21)
                                                             have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q13 _ _ _ 1 q95) (@Eq.refl Bool true)
                                                             have q97 := RankCircuits.Cash.Proof.preR q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q40)
                                                             have q98 := @RankCircuits.Cash.Proof.preL ℝ _ q13 q40 (RankCircuits.Cash.Proof.pre q12 1 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q12 1 q40) 1 q97
                                                             have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 (@Eq.refl Bool true)
                                                             let q100 := RankCircuits.Cash.Proof.pre q13 1 (RankCircuits.Cash.Proof.pre q12 1 q21)
                                                             let q101 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100
                                                             let q102 := RankCircuits.Cash.Proof.pre q13 1 (RankCircuits.Cash.Proof.pre q12 1 q40)
                                                             let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102
                                                             have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q99 (@RankCircuits.Cash.Proof.ajs ℝ q3 q101 q103)
                                                             have q105 := RankCircuits.Cash.Proof.preR q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q48)
                                                             have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q13 _ _ _ 1 q105) (@Eq.refl Bool true)
                                                             let q107 := RankCircuits.Cash.Proof.node q103 q101
                                                             let q108 := RankCircuits.Cash.Proof.pre q13 1 (RankCircuits.Cash.Proof.pre q12 1 q48)
                                                             let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108
                                                             have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q106 (@RankCircuits.Cash.Proof.aj ℝ q3 q107 q109)
                                                             have q111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q94 q110 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                             have q113 := RankCircuits.Cash.Proof.preL q12 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q24)
                                                             have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                                             have q115 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                             have q116 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q12) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q12⁻¹)) (Grains.Proof.pos
                                                               (⟨1, 0, 0⟩) _ q84 rfl) q114 q115
                                                             let q117 := RankCircuits.Cash.Proof.pre q13 1 RankCircuits.Cash.Proof.eps
                                                             have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q117) rfl
                                                             have q119 := @RankCircuits.Cash.Proof.preR ℝ _ q13 q89 RankCircuits.Cash.Proof.eps q89 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q89)
                                                             have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 (@Eq.refl Bool true)
                                                             let q121 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117
                                                             let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90
                                                             have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q120 (@RankCircuits.Cash.Proof.aj ℝ q3 q121 q122)
                                                             have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q125 := @RankCircuits.Cash.Proof.right1 ℝ _ q121 q122 q91 RankCircuits.Cash.Proof.z q121 q124 (@RankCircuits.Cash.Proof.azr ℝ q3 q121)
                                                             have q126 := @RankCircuits.Cash.Proof.left1 ℝ _ q93 q91 (RankCircuits.Cash.Proof.node q121 q122) q121 (RankCircuits.Cash.Proof.node q93 q121) q125
                                                               (@RankCircuits.Cash.Proof.aj ℝ q3 q93 q121)
                                                             have q127 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q107 q109) (RankCircuits.Cash.Proof.node q93 q121)
                                                             have q128 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q126 q127
                                                             have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q131 := @RankCircuits.Cash.Proof.normNeg ℝ _ (payout t * q2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40) q8 q130
                                                             have q132 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                                                             have q133 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q11 q131 q132
                                                             have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q135 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40) (RankCircuits.Cash.Proof.leaf
                                                               ⟨0, 1, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q22 q134 q23
                                                             have q136 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 (RankCircuits.Cash.Proof.normNeg _ _ _ q133 q135) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                             have q137 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q19 q28) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 q130 q23
                                                             have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q140 q138 q23
                                                             have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q144 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (RankCircuits.Cash.Proof.leaf
                                                               ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q142 q143 q23
                                                             have q145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q144 q23
                                                             have q146 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q137 q145)
                                                               (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                             have q147 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q146 e
                                                             have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 rfl
                                                             have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                                             have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
                                                             let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                             let q152 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                                                             have q153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@RankCircuits.Cash.Proof.aj ℝ q3 q151 q152)
                                                             let q154 := RankCircuits.Cash.Proof.node q151 q152
                                                             let q155 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                                                             have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q148 (@RankCircuits.Cash.Proof.aj ℝ q3 q154 q155)
                                                             have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                                             have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                                                             let q159 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                                             have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q157 q158 (@RankCircuits.Cash.Proof.aj ℝ q3 q159 q77)
                                                             let q161 := RankCircuits.Cash.Proof.node q154 q155
                                                             have q162 := @RankCircuits.Cash.Proof.ajs ℝ q3 q161 (RankCircuits.Cash.Proof.node q159 q77)
                                                             have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q160 q162
                                                             have q164 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q147 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q37 rfl) q163
                                                             have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q166 := @RankCircuits.Cash.Proof.left1 ℝ _ q159 q77 q62 RankCircuits.Cash.Proof.z q159 q165 (@RankCircuits.Cash.Proof.azr ℝ q3 q159)
                                                             let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                                                             have q168 := @RankCircuits.Cash.Proof.right0 ℝ _ q62 q167 (RankCircuits.Cash.Proof.node q159 q77) q159 (RankCircuits.Cash.Proof.node q159 q167) q166
                                                               (@RankCircuits.Cash.Proof.aj ℝ q3 q159 q167)
                                                             have q169 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q159 q167) q161
                                                             have q170 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q168 q169
                                                             have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q66) rfl
                                                             have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q13 _ _ _ 1 q68) rfl
                                                             have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@RankCircuits.Cash.Proof.ajs ℝ q3 q167 q62)
                                                             have q174 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q164 (RankCircuits.Cash.Proof.heqMul _ _ _ q74 q173) q170
                                                             have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q13 _ _ _ 1 q85) rfl
                                                             have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
                                                             let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                                             have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@RankCircuits.Cash.Proof.ajs ℝ q3 q122 q177)
                                                             have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q13 _ _ _ 1 q105) rfl
                                                             have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q13 _ _ _ 1 q95) rfl
                                                             have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q98 rfl
                                                             let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
                                                             let q183 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102
                                                             have q184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q180 q181 (@RankCircuits.Cash.Proof.ajs ℝ q3 q182 q183)
                                                             let q185 := RankCircuits.Cash.Proof.node q183 q182
                                                             let q186 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108
                                                             have q187 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q184 q179 (@RankCircuits.Cash.Proof.aj ℝ q3 q185 q186)
                                                             let q188 := RankCircuits.Cash.Proof.node q185 q186
                                                             have q189 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.node q177 q122) q188
                                                             have q190 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q187 q189
                                                             have q191 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q174 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q190
                                                             have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q117
                                                             have q194 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.azr ℝ q3 q193)
                                                             have q195 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q194 (@RankCircuits.Cash.Proof.aj ℝ q3 q177 q193)
                                                             have q196 := @RankCircuits.Cash.Proof.aj ℝ q3 q188 (RankCircuits.Cash.Proof.node q177 q193)
                                                             have q197 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q195 q196
                                                             have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q117) rfl
                                                             have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q119 rfl
                                                             have q200 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q89) q121 q193 q91
                                                               (RankCircuits.Cash.Proof.node q193 q91) q198 q199 (@RankCircuits.Cash.Proof.aj ℝ q3 q193 q91)
                                                             have q201 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q191 (RankCircuits.Cash.Proof.heqMul _ _ _ q116 q200) q197
                                                             have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q204 := @RankCircuits.Cash.Proof.both ℝ _ q103 q101 q183 q182 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q202 q203 q23
                                                             have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q206 := @RankCircuits.Cash.Proof.both ℝ _ q107 q109 q185 q186 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q204 q205 q23
                                                             have q207 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q209 := @RankCircuits.Cash.Proof.both ℝ _ q93 q121 q177 q193 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q207 q208 q23
                                                             have q210 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q107 q109) (RankCircuits.Cash.Proof.node q93 q121) q188
                                                               (RankCircuits.Cash.Proof.node q177 q193) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q206 q209 q23
                                                             have q212 := fun (q1 : ¬payout t * q2 + payoff p t ≤ SlotList.total (input t) h + Scale.slack P.s (vol t)) =>
                                                               have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                               have q65 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q37 rfl) q64 :);
                                                               have q81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q65 (RankCircuits.Cash.Proof.heqMul _ _ _ q74 q70) q80 :);
                                                               have q112 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q81 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q84 rfl) q111 :);
                                                               have q129 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q112 (RankCircuits.Cash.Proof.heqMul _ _ _ q116 q123) q128 :);
                                                               have q211 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q129 q201 q210 :); (RankCircuits.Cash.Proof.hfalse q211 :)
                                                             exact Classical.byContradiction q212))

theorem payout_nn (t : P.Trade) : 0 ≤ t.payout := by
  unfold payout; split <;> (first
                            | (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               let q3 : ℝ := Nat.cast P.s.l
                               have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q3⁻¹)) q4
                               have q6 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))
                               have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q5 q6
                               have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q10 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                               have q11 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q8 q9 q10
                               have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q11) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                               have q14 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                               have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q14
                               have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ q3 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                               have q17 := Grains.Proof.pre_pos _ 1 _ q16 Grains.Proof.eps_pos
                               let q18 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                               have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q18) rfl
                               have q20 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)
                               have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q20) rfl
                               have q22 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1
                                 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)))
                               have q23 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q19 q21 q22
                               have q25 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)
                               have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q25) rfl
                               have q27 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)))
                                 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q28 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q26 q27
                               have q29 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                               have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                               have q31 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps))
                               have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q31 (@Eq.refl Bool true)
                               have q33 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1
                                 (RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps)))
                               have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q30 q32 q33
                               have q36 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ q3 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
                               have q37 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q14 0 0 _ 1 RankCircuits.Cash.Proof.eps q18 q36 rfl
                               have q38 := Grains.Proof.repay 1000000 1 1 RankCircuits.Cash.Proof.eps q18 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                 ⟨1, 0, 0⟩ q18)) (Grains.Proof.b_one 1000000 rfl) q37 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q39 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999⟩) rfl
                               have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 0⟩) q29 rfl
                               have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q18) rfl
                               have q42 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q43 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 q39 q42
                               have q44 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q18 (⟨1, 0, 999999⟩) (⟨999999, 0, 999999⟩) (⟨1, 0, 0⟩) rfl
                               have q45 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
                               have q46 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q43 (Grains.Proof.pos (⟨999999, 0, 999999⟩) _ q17 rfl) (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q44 q45)
                               have q48 := fun (q1 : ¬0 ≤ 1 - Scale.disc P.s) => have q13 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                 have q24 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q13 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q17 rfl) q23 :); have q35 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q24
                                 (RankCircuits.Cash.Proof.heqMul _ _ _ q28 q34) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q47 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q35 q46
                                 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true)) q10) :); (RankCircuits.Cash.Proof.hfalse q47 :)
                               exact Classical.byContradiction q48)
                            | (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q3
                               have q5 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q4 q5
                               have q8 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                               have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q11 := fun (q1 : @Not (@LE.le ℝ _ 0 1)) => have q7 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q6 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                 (RankCircuits.Cash.Proof.hfalse (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q7 q8 q9) :)
                               exact Classical.byContradiction q11))

/-- Uniform lower bound lets us round frequencies upward. -/
theorem excess_low {p : P.Table} {h : P.Heights} (hp : P.Blanket p) (cap : P.Cap h)
    (t : P.Trade) :
    -((P.s.M : ℝ)^30) ≤ t.excess p h := by
  have pos : 0 ≤ t.payout * t.output.total h :=
    mul_nonneg (payout_nn _) (SlotList.total_nn (fun _ => cap.nn _))
  unfold excess debt
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast P.s.M
   let q3 := payoff p t
   let q4 := SlotList.total (output t) h
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) q7
   let q9 := RankCircuits.Cash.Proof.pre |q3| 1 RankCircuits.Cash.Proof.eps
   have q10 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q3|)) q8 q10
   have q12 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q3)
   have q13 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (And.left (And.right q12))
   have q14 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q14
   have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
   have q21 := Grains.Proof.pre_pos _ 1 _ q20 Grains.Proof.eps_pos
   have q22 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q17 q18) q21
   have q23 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q6)
   let q24 : ℝ := Nat.cast P.s.G
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q23) (@Eq.refl Bool true)
   have q26 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q26) (@Eq.refl Bool true)
   have q28 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q25 q27 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q29 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q13 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q28
   have q30 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (payout t)
   have q31 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)
   have q32 := RankCircuits.Cash.Proof.preL (payout t) _ _ _ 1 q31
   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q30 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q33
   have q35 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q36 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q35
   have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 q36 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   have q38 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q37 pos
   let q39 := RankCircuits.Cash.Proof.pre (payout t) 1 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)
   have q40 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q39)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q40) (@Eq.refl Bool true)
   have q42 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q38 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q41
   have q43 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q43) rfl
   have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q44
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q43) rfl
   have q47 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q46
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q43) rfl
   have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q48
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q43) rfl
   have q51 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q50
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q43) rfl
   have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q43) rfl
   have q55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q54
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q43) rfl
   have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q56
   let q58 := RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps
   have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (SlotList.total (input t) h)
   have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q62 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   have q63 := @RankCircuits.Cash.Proof.normNeg ℝ _ (payout t * q4) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) q62 q34 q61
   let q64 := RankCircuits.Cash.Proof.pre (SlotList.total (input t) h) 1 RankCircuits.Cash.Proof.eps
   let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q60 q63 (@RankCircuits.Cash.Proof.aj ℝ q5 q65 q62)
   have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q69 := @RankCircuits.Cash.Proof.both ℝ _ q65 q62 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q67 q68 q35
   have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q66 q69) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q71 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (vol t) q24
   let q72 := RankCircuits.Cash.Proof.pre q24⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q73 := RankCircuits.Cash.Proof.preL (vol t) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q72)
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   have q75 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (vol t)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q24⁻¹)) q74
   have q76 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q2⁻¹)) (Eq.trans q71 q75) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q77 := RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q79 := RankCircuits.Cash.Proof.pre (vol t) 1 q72
   have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q78 q35
   have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 (RankCircuits.Cash.Proof.normNeg _ _ _ q76 q81) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q86 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   have q87 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q6) q86 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q84 q85 q35
   have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q87 q83 q35
   have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q89 q61 q35
   have q91 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q88 q90 q35
   let q92 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q93 := @RankCircuits.Cash.Proof.ajs ℝ q5 q92 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   let q94 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q92
   have q95 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q93 (@RankCircuits.Cash.Proof.aj ℝ q5 q94 q86)
   let q96 := RankCircuits.Cash.Proof.node q94 q86
   let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
   have q98 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.aj ℝ q5 q96 q97)
   have q99 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q96 q97) (RankCircuits.Cash.Proof.node q65 q62)
   have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q59) (RankCircuits.Cash.Proof.normNeg _ _ _ q82 q91) (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q98 q99)
   have q102 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q17 q18) Grains.Proof.eps_pos
   have q103 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q6)
   have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q103 rfl
   have q105 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q58)
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 rfl
   let q107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q6)
   let q108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q58)
   have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q106 (@RankCircuits.Cash.Proof.aj ℝ q5 q107 q108)
   have q110 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q79 RankCircuits.Cash.Proof.eps q79 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q79)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 (@Eq.refl Bool true)
   let q112 := RankCircuits.Cash.Proof.node q107 q108
   let q113 := RankCircuits.Cash.Proof.pre q24 1 q79
   let q114 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q113
   have q115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q111 (@RankCircuits.Cash.Proof.ajs ℝ q5 q112 q114)
   have q116 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q77)
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
   let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q77)
   have q119 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q114 q112) q118
   have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q115 q117 q119
   have q121 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64)
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
   have q123 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q39)
   have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q123 rfl
   let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q64)
   let q126 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q39)
   have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q124 (@RankCircuits.Cash.Proof.aj ℝ q5 q125 q126)
   have q128 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q127 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q130 := RankCircuits.Cash.Proof.pre (vol t) 1 RankCircuits.Cash.Proof.eps
   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q130) rfl
   have q132 := RankCircuits.Cash.Proof.preR (vol t) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q72)
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q24 _ _ _ 1 q132) (@Eq.refl Bool true)
   have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q133 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q135 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q72)
   have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
   have q137 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q24 1 q72)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q138 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q24) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q24⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q102 rfl) q136 q137
   have q139 := @RankCircuits.Cash.Proof.ajs ℝ q5 q126 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130)
   let q140 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130) q126
   have q141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.aj ℝ q5 q125 q140)
   have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @RankCircuits.Cash.Proof.left0 ℝ _ q114 q112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113) RankCircuits.Cash.Proof.z q112 q142 (@RankCircuits.Cash.Proof.azl ℝ q5 q112)
   have q144 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q143 (@RankCircuits.Cash.Proof.aj ℝ q5 q112 q118)
   have q145 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q125 q140) (RankCircuits.Cash.Proof.node q112 q118)
   have q146 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q144 q145
   have q148 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q130)
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q24 q39 _ _ 1 q40) rfl
   let q151 := RankCircuits.Cash.Proof.pre q2 1 q130
   let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q151
   let q153 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q2 1 q39)
   let q154 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q153
   have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q150 (@RankCircuits.Cash.Proof.ajs ℝ q5 q152 q154)
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q24 q64 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 q64 _ q64 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64))) rfl
   let q157 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q2 1 q64)
   let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q157
   have q159 := @RankCircuits.Cash.Proof.ajs ℝ q5 q158 (RankCircuits.Cash.Proof.node q154 q152)
   have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q155 q159
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q24 q6 _ _ 1 q23) rfl
   have q162 := RankCircuits.Cash.Proof.preL q24 _ _ _ 1 (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 1 q43)
   have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q162 rfl
   let q164 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q2 1 q6)
   let q165 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q164
   let q166 := RankCircuits.Cash.Proof.pre q2 31 RankCircuits.Cash.Proof.eps
   let q167 := RankCircuits.Cash.Proof.pre q24 1 q166
   let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167
   have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q163 (@RankCircuits.Cash.Proof.ajs ℝ q5 q165 q168)
   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q24 q77 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 q77 _ q77 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q77))) rfl
   let q171 := RankCircuits.Cash.Proof.node q168 q165
   let q172 := RankCircuits.Cash.Proof.pre q2 1 q77
   let q173 := RankCircuits.Cash.Proof.pre q24 1 q172
   have q174 := @RankCircuits.Cash.Proof.aj ℝ q5 q171 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173)
   have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q170 q174
   have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q175 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q178 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q77)
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
   have q180 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q172) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q181 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q2⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q179 q180
   let q182 := RankCircuits.Cash.Proof.pre q24 1 RankCircuits.Cash.Proof.eps
   have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q182) rfl
   have q184 := @RankCircuits.Cash.Proof.preR ℝ _ q24 q172 RankCircuits.Cash.Proof.eps q172 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q172)
   have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q184 (@Eq.refl Bool true)
   let q186 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
   have q187 := @RankCircuits.Cash.Proof.ajs ℝ q5 q186 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173)
   have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q185 q187
   have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q191 := @RankCircuits.Cash.Proof.right0 ℝ _ q154 q152 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153) RankCircuits.Cash.Proof.z q152 q190 (@RankCircuits.Cash.Proof.azl ℝ q5 q152)
   let q192 := RankCircuits.Cash.Proof.node q186 q158
   have q193 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q191 (@RankCircuits.Cash.Proof.aj ℝ q5 q152 q192)
   have q194 := @RankCircuits.Cash.Proof.aj ℝ q5 q171 (RankCircuits.Cash.Proof.node q152 q192)
   have q195 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q193 q194
   have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q198 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (vol t)) q197
   have q199 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q45 q198 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q200 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q199 (@vol_le P t)
   have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q148 rfl
   let q202 := RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps
   let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q202
   have q204 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q151) q203
   have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q46 q204
   have q206 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q200 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q205
   have q207 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q208 := @RankCircuits.Cash.Proof.left0 ℝ _ q152 q192 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q151) RankCircuits.Cash.Proof.z q192 q207 (@RankCircuits.Cash.Proof.azl ℝ q5 q192)
   have q209 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q208 (@RankCircuits.Cash.Proof.aj ℝ q5 q203 q192)
   have q210 := @RankCircuits.Cash.Proof.aj ℝ q5 q171 (RankCircuits.Cash.Proof.node q203 q192)
   have q211 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q209 q210
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q43) rfl
   have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q213
   have q215 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
   have q216 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q214 (RankCircuits.Cash.Proof.normNeg _ _ _ q60 q67) q215
   have q217 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q216 (Cap.bound cap (@in_good P t))
   have q218 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q43)
   have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
   have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q24 q64 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q2 q64 _ q64 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64))) rfl
   let q221 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
   let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q221
   have q223 := @RankCircuits.Cash.Proof.aj ℝ q5 q222 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q157)
   have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q220 q223
   have q225 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q217 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q224
   have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q227 := @RankCircuits.Cash.Proof.left1 ℝ _ q186 q158 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q157) RankCircuits.Cash.Proof.z q186 q226 (@RankCircuits.Cash.Proof.azr ℝ q5 q186)
   have q228 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q227 (@RankCircuits.Cash.Proof.aj ℝ q5 q203 q186)
   let q229 := RankCircuits.Cash.Proof.node q203 q186
   have q230 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q171 q222) q229
   have q231 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q171 q222) q228 q230
   have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q234 := @RankCircuits.Cash.Proof.right1 ℝ _ q168 q165 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164) RankCircuits.Cash.Proof.z q168 q233 (@RankCircuits.Cash.Proof.azr ℝ q5 q168)
   have q235 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q234 (@RankCircuits.Cash.Proof.aj ℝ q5 q168 q222)
   let q236 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q2 1 q9)
   let q237 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q236
   let q238 := RankCircuits.Cash.Proof.node q237 q203
   have q239 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q237 q203) (@RankCircuits.Cash.Proof.aj ℝ q5 q238 q186)
   have q240 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q168 q222) (RankCircuits.Cash.Proof.node q238 q186)
   have q241 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q235 q239 q240
   have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q43) rfl
   have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q43) rfl
   have q245 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q244
   have q246 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q245 q243
   have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q248 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q3|)) q247
   have q249 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
   have q250 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q246 q248 q249
   have q251 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q250 (Blanket.payoff hp t)
   have q252 := RankCircuits.Cash.Proof.preR q24 _ _ _ 1 (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q43)
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 rfl
   have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q24 _ _ _ 1 q26) rfl
   let q255 := RankCircuits.Cash.Proof.pre q24 1 (RankCircuits.Cash.Proof.pre q2 25 RankCircuits.Cash.Proof.eps)
   let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255
   have q257 := @RankCircuits.Cash.Proof.aj ℝ q5 q256 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236)
   have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q254 q257
   have q259 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q251 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q258
   let q260 := RankCircuits.Cash.Proof.node q222 q256
   have q261 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q222 q256) (@RankCircuits.Cash.Proof.aj ℝ q5 q168 q260)
   have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q236 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q263 := @RankCircuits.Cash.Proof.left0 ℝ _ q237 q203 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236) RankCircuits.Cash.Proof.z q203 q262 (@RankCircuits.Cash.Proof.azl ℝ q5 q203)
   have q264 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q263 (@RankCircuits.Cash.Proof.aj ℝ q5 q203 q186)
   have q265 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q168 q260) q229
   have q266 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q261 q264 q265
   have q268 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 25 31 _ 6 _ _ (Grains.Proof.nil q2) rfl
   have q269 := Grains.Proof.step _ _ _ q17 q18 1 1 _ 384 (RankCircuits.Cash.Proof.pre q2 25 RankCircuits.Cash.Proof.eps) q166 q268 rfl
   have q270 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 12288 q255 q167 q269 rfl
   have q271 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 393216 q255 q167 q270 rfl
   have q272 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q14 0 0 _ 393216 q255 q167 q271 rfl
   let q273 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
   have q274 := Grains.Proof.repay 1000000 393216 13 q255 q167 (RankCircuits.Cash.Proof.node q273 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q255))
     (Grains.Proof.b_one 1000000 rfl) q272 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q275 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q167) rfl
   have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q255) rfl
   let q278 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q167
   let q279 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q255
   have q280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@RankCircuits.Cash.Proof.aj ℝ q5 q278 q279)
   have q281 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q274 q275 q280
   have q282 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 5 31 _ 26 _ _ (Grains.Proof.nil q2) rfl
   have q283 := Grains.Proof.step _ _ _ q17 q18 1 1 _ 1664 (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps) q166 q282 rfl
   have q284 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 53248 q221 q167 q283 rfl
   have q285 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1703936 q221 q167 q284 rfl
   have q286 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q14 0 0 _ 1703936 q221 q167 q285 rfl
   have q287 := Grains.Proof.repay 1000000 1703936 13 q221 q167 (RankCircuits.Cash.Proof.node q273 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q221))
     (Grains.Proof.b_one 1000000 rfl) q286 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q273)
   have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q221) rfl
   let q289 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q221
   have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q288 (@RankCircuits.Cash.Proof.aj ℝ q5 q278 q289)
   have q291 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q287 q275 q290
   have q292 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q167 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q293 := RankCircuits.Cash.Proof.node q289 q279
   have q294 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q167) q293
   have q295 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q292 (@RankCircuits.Cash.Proof.ajs ℝ q5 q279 q289) q294
   have q296 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q281 q291 q295
   have q297 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 3 31 _ 28 _ _ (Grains.Proof.nil q2) rfl
   have q298 := Grains.Proof.step _ _ _ q17 q18 0 1 _ 1793 q202 q166 q297 rfl
   have q299 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 57376 q202 q167 q298 rfl
   have q300 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1836032 q202 q167 q299 rfl
   have q301 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q14 0 0 _ 1836032 q202 q167 q300 rfl
   have q302 := Grains.Proof.repay 1000000 1836032 13 q202 q167 (RankCircuits.Cash.Proof.node q273 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q202))
     (Grains.Proof.b_one 1000000 rfl) q301 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q273)
   have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q202) rfl
   let q304 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q202
   have q305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q303 (@RankCircuits.Cash.Proof.aj ℝ q5 q278 q304)
   have q306 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q302 q275 q305
   have q307 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q167 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q308 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q167
   have q309 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q307 (@RankCircuits.Cash.Proof.aj ℝ q5 q308 q293)
   have q310 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q308 q293) q304
   have q311 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q309 q310
   have q312 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q296 q306 q311
   have q313 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 0 31 _ 31 _ _ (Grains.Proof.nil q2) rfl
   have q314 := Grains.Proof.step _ _ _ q17 q18 1 1 _ 1984 RankCircuits.Cash.Proof.eps q166 q313 rfl
   have q315 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 63488 q182 q167 q314 rfl
   have q316 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2031616 q182 q167 q315 rfl
   have q317 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q14 0 0 _ 2031616 q182 q167 q316 rfl
   have q318 := Grains.Proof.repay 1000000 2031616 13 q182 q167 (RankCircuits.Cash.Proof.node q273 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q182))
     (Grains.Proof.b_one 1000000 rfl) q317 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q273)
   have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q182) rfl
   let q320 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182
   have q321 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q319 (@RankCircuits.Cash.Proof.aj ℝ q5 q278 q320)
   have q322 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q318 q275 q321
   have q323 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q167 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q324 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q167
   have q325 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q323 (@RankCircuits.Cash.Proof.aj ℝ q5 q324 q293)
   let q326 := RankCircuits.Cash.Proof.node q304 q320
   have q327 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q324 q293) q326
   have q328 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q325 (@RankCircuits.Cash.Proof.aj ℝ q5 q304 q320) q327
   have q329 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q312 q322 q328
   have q330 := Grains.Proof.pre_pos _ 31 _ q20 Grains.Proof.eps_pos
   have q331 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q17 q18) q330
   have q332 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q331 rfl
   have q333 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q167 (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q334 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q333 (@RankCircuits.Cash.Proof.aj ℝ q5 q273 q293)
   have q335 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q273 q293) q326
   have q336 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q334 q335
   have q337 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q329 q332 q336
   have q338 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q339 q340 q35
   have q342 := @RankCircuits.Cash.Proof.both ℝ _ q168 q260 q273 q293 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q338 q341 q35
   have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q344 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q343 q344 q35
   have q346 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q168 q260) q229 (RankCircuits.Cash.Proof.node q273 q293) q326 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q342 q345 q35
   have q348 := fun (q1 : (¬-q2 ^ 30 ≤ q3 - (SlotList.total (input t) h - payout t * q4) - Scale.slack P.s (vol t) :)) => have q101 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q100
     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q129 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q101 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q102 rfl) q128 :);
     have q147 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q129 (RankCircuits.Cash.Proof.heqMul _ _ _ q138 q134) q146 :); have q177 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q147
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q176 :); have q189 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q177 (RankCircuits.Cash.Proof.heqMul _ _ _ q181 q188)
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q186 q171 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q171 _ _ _ q171 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q173 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q171))
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q158 q186 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q158 q186) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q171 _)) :);
     have q196 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 q189 q195 :);
     have q212 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q196 q206 q211 :);
     have q232 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q212 q225 q231 :);
     have q242 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 q232 q241 :);
     have q267 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q242 q259 q266 :);
     have q347 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q267 q337 q346 :); (RankCircuits.Cash.Proof.hfalse q347 :)
   exact Classical.byContradiction q348)

/-- Excess affine in prices and heights. -/
theorem excess_blend {p q : P.Table} {h k : P.Heights} (t : P.Trade) (m : Blend) :
    m.Mix (t.excess p h) (t.excess q k) (t.excess (m.of p q) (m.of h k)) :=
  Blend.sub (Blend.sub (t.payoff_blend m) (by unfold debt; (set_option backward.isDefEq.respectTransparency false in
                                                            have qq3 := fun (qq1 : (input t).I) => @Blend.val m (h ((input t).slot qq1)) (k ((input t).slot qq1))
                                                            have qq6 := fun (qq4 : (output t).I) => @Blend.val m (h ((output t).slot qq4)) (k ((output t).slot qq4))
                                                            have qq7 := Blend.neg (@Blend.mul _ _ _ _ (payout t) (Blend.total qq6))
                                                            exact @id (Blend.Mix m (SlotList.total (input t) h - payout t * SlotList.total (output t) h) (SlotList.total (input t) k - payout t * SlotList.total (output t) k) (SlotList.total
                                                              (input t) (Blend.of m h k) - payout t * SlotList.total (output t) (Blend.of m h k))) (Blend.add (Blend.total qq3) qq7)))) (Blend.const _)

end Trade
end OAI.NumberTheory.EllipticRank.Inv.Palette
