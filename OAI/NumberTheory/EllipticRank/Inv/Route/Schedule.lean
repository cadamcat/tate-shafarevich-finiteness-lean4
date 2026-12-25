-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Route.Grow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

/-- Route with matched job totals, redemption stock and few fast steps,
from cheap initial cargo (see `budget`). -/
structure Schedule (r : B.Play) where
  units : ℕ
  large : P.s.G^8 ≤ units
  few : units ≤ P.s.G^9
  runs : ℕ
  runs_le : runs ≤ P.s.l^2
  last : P.Cargo
  route : r.Route (r.start units) last units units runs
  due : units • r.due ≤ last

private theorem level (P : Palette) :
    ∃ n ≤ P.s.J, P.s.G^8 ≤ 2^n ∧ 2^n ≤ 2 * P.s.G^8 := by
  have h := (show P.s.G^8 ≤ P.s.M by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                      let q4 : ℝ := Nat.cast P.s.G
                                      have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q3) rfl
                                      have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q5
                                      have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q3) rfl
                                      have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q3) rfl
                                      have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) q8
                                      have q10 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q2 P.s.G 8) q9
                                      have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.M)
                                      have q12 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q11 (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                      have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      let q14 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast P.s.M) 1 RankCircuits.Cash.Proof.eps
                                      have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q16 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                      have q17 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q15 q16
                                      have q18 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast P.s.M) RankCircuits.Cash.Proof.eps) _ _ q12 q17
                                      let q19 := RankCircuits.Cash.Proof.pre q4 8 RankCircuits.Cash.Proof.eps
                                      have q20 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q21 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19))
                                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                      have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q18 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q20 q21)
                                      have q24 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                      have q25 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q24
                                      have q26 := Grains.Proof.lower _ _ _ q25 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                      have q27 := Grains.Proof.lower _ _ _ q26 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                      have q28 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                      have q29 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                      have q30 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q27 q28) (Grains.Proof.head _ _ _ _ q29) 0 1 _ 1 _ _ (Grains.Proof.nil (Nat.cast P.s.M)) rfl
                                      have q31 := Grains.Proof.step _ _ _ q27 q28 8 0 _ 56 RankCircuits.Cash.Proof.eps q14 q30 rfl
                                      have q32 := Grains.Proof.step _ _ _ q26 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 1792 q19 q14 q31 rfl
                                      have q33 := Grains.Proof.step _ _ _ q25 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 57344 q19 q14 q32 rfl
                                      have q34 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 57344 q19 q14 q33 rfl
                                      have q35 := Grains.Proof.repay 1000000 57344 13 q19 q14 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q19) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) (Grains.Proof.b_one 1000000 rfl) q34 rfl
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q36 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                      have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q19) rfl
                                      have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q14) rfl
                                      have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19) (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q14)
                                      have q40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q39
                                      have q41 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q35 q36 q40
                                      have q42 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                      have q43 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q41 q42 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q44 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q27 q28) (Grains.Proof.head _ _ _ _ q29)
                                      have q45 := Grains.Proof.pre_pos _ 1 _ q44 Grains.Proof.eps_pos
                                      have q46 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q45 rfl
                                      have q47 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q14 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                        (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                      have q48 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19))
                                        (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
                                      have q49 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q43 q46 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q47 q48)
                                      have q51 := fun (q1 : (¬P.s.G ^ 8 ≤ P.s.M :)) => have q23 := (@RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) P.s.M (P.s.G ^ 8 :) rfl
                                        (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q50 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q22 q23) q49
                                        (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q19 _ _ rfl) q16)
                                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) q16) :); (RankCircuits.Cash.Proof.hfalse q50 :)
                                      exact Classical.byContradiction q51)).trans P.s.M_le
  generalize P.s.J = j at h ⊢
  induction j with
  | zero =>
    exact ⟨0,le_rfl,h,by rw [pow_zero]; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := 2 * P.s.G ^ 8
                                         have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                         have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                         have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                         have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                         have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                         have q8 := Grains.Proof.pre_pos _ 8 _ (Grains.Proof.lower _ _ _ q6 q7) Grains.Proof.eps_pos
                                         let q9 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         have q10 := @RankCircuits.Cash.Rules.castNatMul ℝ q9 2 (P.s.G ^ 8 :)
                                         have q11 := @RankCircuits.Cash.Proof.epsL ℝ q9 RankCircuits.Cash.Proof.eps
                                         let q12 : ℝ := Nat.cast P.s.G
                                         have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 1 1 q11) rfl
                                         have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q13
                                         have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 2 2 q11) rfl
                                         have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                         have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 4 4 q11) rfl
                                         have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                         have q19 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q9 P.s.G 8) q18
                                         have q20 := @RankCircuits.Cash.Proof.epsL ℝ q9 (RankCircuits.Cash.Proof.pre q12 8 RankCircuits.Cash.Proof.eps)
                                         have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q20 rfl
                                         have q22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 2) q19 q21
                                         have q23 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q10 q22) (@RankCircuits.Cash.Proof.normOne ℝ q9) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                         have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre q12 8 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q26 := @RankCircuits.Cash.Proof.azl ℝ q9 RankCircuits.Cash.Proof.z
                                         have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q25 q26
                                         have q28 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q23 q27
                                         have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 1) q28 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                         have q31 := @RankCircuits.Cash.Proof.epsR ℝ q9 (RankCircuits.Cash.Proof.pre q12 8 RankCircuits.Cash.Proof.eps)
                                         have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q31 rfl
                                         have q34 := Grains.Proof.pos (⟨2, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                         have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q37 := fun (q1 : ¬1 ≤ q2) => have q30 := (@RankCircuits.Cash.Proof.sendGap ℝ q9 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 1 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                           have q33 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q8 rfl) (RankCircuits.Cash.Proof.certify _ _ _ _ q29 q30) q32 :);
                                           have q36 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q33 q34 q35 :); (RankCircuits.Cash.Proof.hfalse q36 :)
                                         exact Classical.byContradiction q37)⟩
  | succ j ih =>
    by_cases g : P.s.G^8 ≤ 2^j
    · obtain ⟨n,l,e⟩ := ih g
      exact ⟨n,Nat.le_succ_of_le l,e⟩
    · exact ⟨_,le_rfl,h,by rw [pow_succ]; omega⟩

/-- Use growth to reach order G^8 or more units in at most J stages. -/
theorem schedule (r : B.Play) : Nonempty (Schedule r) := by
  obtain ⟨n,le,lo,up⟩ := level P
  obtain ⟨u,e,m,ge,route⟩ := r.stages n
  exact ⟨⟨u,by (set_option backward.isDefEq.respectTransparency false in
                let q2 := P.s.G ^ 8
                let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                let q5 : ℝ := Nat.cast P.s.G
                have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q4) rfl
                have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q6
                have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q4) rfl
                have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q4) rfl
                have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q7 q8) q9
                have q11 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 P.s.G 8) q10
                let q12 := RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps
                have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q3 ((Nat.cast 2 ^ n : ℝ) :)
                have q15 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 2 n) q14
                have q16 := @RankCircuits.Cash.Proof.ajs ℝ q3 ((RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps) : ℝ) :) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q15 (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q13) q16
                have q18 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (2 ^ n :) lo
                have q19 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q19
                have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                have q22 := Grains.Proof.pre_pos _ 1 _ q21 Grains.Proof.eps_pos
                let q23 := P.s.l
                have q24 := RankCircuits.Cash.Proof.preR (Nat.cast q23) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q12)
                have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                have q26 := @RankCircuits.Cash.Proof.epsR ℝ q3 ((RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps : ℝ) :)
                have q27 := RankCircuits.Cash.Proof.preR (Nat.cast q23) _ _ _ 1 q26
                have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                let q29 := RankCircuits.Cash.Proof.pre (Nat.cast q23) 1 q12
                have q30 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29) ((RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q23) 1 (RankCircuits.Cash.Proof.pre
                  (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps)) : ℝ) :)
                have q31 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q25 q28 q30
                have q32 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q17 q18) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q31
                have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q35 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                have q36 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q34 q35
                have q37 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast u) RankCircuits.Cash.Proof.eps) _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                  (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q36
                have q38 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                have q39 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) (RankCircuits.Cash.Proof.leaf
                  ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps))
                have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q11 q37 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q38 q39)
                have q42 := @RankCircuits.Cash.Rules.castNatMul ℝ q3 q23 (2 ^ n :)
                have q43 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast q23)
                have q44 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 2 n) q14
                have q45 := @RankCircuits.Cash.Proof.epsL ℝ q3 ((RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps : ℝ) :)
                have q46 := RankCircuits.Cash.Proof.preL (Nat.cast q23) _ _ _ 1 q45
                have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                have q48 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q43 q44 q47
                have q49 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q3 u q23) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q43 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                let q50 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q23) 1 RankCircuits.Cash.Proof.eps
                have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q52 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q51 q35
                have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q42 q48) (RankCircuits.Cash.Proof.normNeg _ _ _ q49 q52) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                have q54 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.eq (u + q23) (q23 * 2 ^ n :) e
                have q55 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)
                have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q50) rfl
                have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                have q59 := @RankCircuits.Cash.Proof.epsR ℝ q3 ((RankCircuits.Cash.Proof.pre (Nat.cast q23) 1 (RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps) : ℝ) :)
                have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q59 (@Eq.refl Bool true)
                have q61 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                  ⟨1, 0, 0⟩ q50)) ((RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q23) 1 (RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps)) : ℝ) :)
                have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q58 q60 q61
                have q63 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q53 q54) q62
                have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q65 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
                have q66 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) (RankCircuits.Cash.Proof.leaf
                  ⟨1, 0, 0⟩ q50)
                have q67 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q64 q65) q66
                have q68 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12))
                  (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50)) ((RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q23) 1 (RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps)) : ℝ) :)
                have q71 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                have q72 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                have q73 := Grains.Proof.step _ _ _ q71 q72 8 8 _ 0 _ _ (Grains.Proof.nil q5) rfl
                have q74 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 0 q12 q12 q73 rfl
                have q75 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 1 _ 1 q12 q12 q74 rfl
                have q76 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q19 0 0 _ 1 q12 q29 q75 rfl
                let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                have q78 := Grains.Proof.repay 1000000 1 1 q12 q29 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q12) q77) (Grains.Proof.b_one 1000000 rfl) q76 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                have q79 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl
                have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q12) rfl
                have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q29) rfl
                have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q81 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                have q83 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q78 q79 q82
                have q84 := Grains.Proof.step _ _ _ q71 q72 0 8 _ 8 _ _ (Grains.Proof.nil q5) rfl
                have q85 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 256 RankCircuits.Cash.Proof.eps q12 q84 rfl
                have q86 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 1 _ 8192 RankCircuits.Cash.Proof.eps q12 q85 rfl
                have q87 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q19 0 0 _ 8192 q50 q29 q86 rfl
                have q88 := Grains.Proof.repay 1000000 8192 13 q50 q29 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q50) q77)
                  (Grains.Proof.b_one 1000000 rfl) q87 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q77)
                have q89 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q50) rfl
                have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                  (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q29) rfl
                have q92 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q29)
                have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q91 q92
                have q94 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q88 q89 q93
                have q95 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q29 (⟨1, 0, 999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                  (⟨1000000000000000000000000000000000000000000000000000000000000000000000001, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                have q96 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (RankCircuits.Cash.Proof.leaf
                  ⟨1000000000000000000000000000000000000000000000000000000000000000000000001, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q29)
                have q97 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (RankCircuits.Cash.Proof.leaf
                  ⟨1000000000000000000000000000000000000000000000000000000000000000000000001, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q29))
                have q98 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q95 q96) q97
                have q99 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q83 q94 q98
                have q100 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                have q101 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q99 q100 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                have q102 := Grains.Proof.pre_pos _ 8 _ (Grains.Proof.lower _ _ _ q71 q72) Grains.Proof.eps_pos
                have q103 := Grains.Proof.pos (⟨999998999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
                  (Grains.Proof.pre_pos _ 1 _ q21 q102) rfl
                have q104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q101 q103 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q77 _
                  (@RankCircuits.Cash.Proof.aLeaf ℝ _ q29 _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q77)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                have q106 := fun (q1 : ¬q2 ≤ u) => have q41 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) u q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                  have q69 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q40 q41) q63 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q67 q68) :);
                  have q70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q32 q69 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                  (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                  have q105 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q70 q104 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                  (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q13 q35) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q77 _ _ _ q51 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) q35) q35) :);
                  (RankCircuits.Cash.Proof.hfalse q105 :)
                exact Classical.byContradiction q106),by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := P.s.G
                                                          let q3 := q2 ^ 9
                                                          let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                          have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast u)
                                                          have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                          let q7 : ℝ := Nat.cast q2
                                                          have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                                                          have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                                                          have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
                                                          have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 4 q6) rfl
                                                          have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) q11
                                                          have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 8 1 q6) rfl
                                                          have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q13
                                                          have q15 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 9) q14
                                                          have q16 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q15 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                          have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          let q18 := RankCircuits.Cash.Proof.pre q7 9 RankCircuits.Cash.Proof.eps
                                                          have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q20 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                          have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q17 q19 q20
                                                          have q22 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q16 q21
                                                          have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q22 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                          let q25 := P.s.l
                                                          have q26 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 q25 (2 ^ n :)
                                                          let q27 : ℝ := Nat.cast q25
                                                          have q28 := @RankCircuits.Cash.Proof.normAtom ℝ q4 ((Nat.cast 2 ^ n : ℝ) :)
                                                          have q29 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 2 n) q28
                                                          let q30 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast 2 ^ n) 1 RankCircuits.Cash.Proof.eps
                                                          have q31 := RankCircuits.Cash.Proof.preL q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q30)
                                                          have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                          have q33 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q27) q29 q32
                                                          have q34 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q4 u q25) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ q27 _ _ _ q5 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q27)
                                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                          let q35 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast u) 1 RankCircuits.Cash.Proof.eps
                                                          have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          let q37 := RankCircuits.Cash.Proof.pre q27 1 RankCircuits.Cash.Proof.eps
                                                          have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q39 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q38 q20
                                                          have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q26 q33) (RankCircuits.Cash.Proof.normNeg _ _ _ q34 q39) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                          have q41 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.eq (u + q25) (q25 * 2 ^ n :) e
                                                          have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q35) rfl
                                                          have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q37) rfl
                                                          have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q43 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                          let q45 := RankCircuits.Cash.Proof.pre q27 1 q30
                                                          have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q45) (@Eq.refl Bool true)
                                                          let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                                          let q48 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45
                                                          have q49 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q47) q48
                                                          have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q46 q49
                                                          have q51 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q40 q41) q50
                                                          have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q45) rfl
                                                          have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q35) rfl
                                                          have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q37) rfl
                                                          have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                          let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                                                          let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45
                                                          have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q56) q57
                                                          have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q52 q58
                                                          have q60 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q56 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35) RankCircuits.Cash.Proof.z q56 q36
                                                            (@RankCircuits.Cash.Proof.azl ℝ q4 q56)
                                                          have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q56
                                                          have q62 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                                                            (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35) q56) q56 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                            ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q56) q60 q61
                                                          let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                                                          have q64 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q56)
                                                            (RankCircuits.Cash.Proof.node q57 q63)
                                                          have q65 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.ajs ℝ q4 q63 q57) q64
                                                          have q67 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 2 (q2 ^ 8 :)
                                                          let q68 := RankCircuits.Cash.Proof.pre q7 8 RankCircuits.Cash.Proof.eps
                                                          have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q68) rfl
                                                          have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatPow ℝ _ q2 _) q12) q69
                                                          have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q72 := RankCircuits.Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatPow ℝ q4 2 n) q28) q71
                                                          have q73 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                                                          have q74 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q67 q70) q72 q73
                                                          have q75 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (2 ^ n :) (2 * q2 ^ 8 :) up
                                                          have q76 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                          have q77 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q76
                                                          have q78 := Grains.Proof.lower _ _ _ q77 (@Grains.Proof.head _ q27 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                          have q79 := Grains.Proof.pre_pos _ 1 _ q78 Grains.Proof.eps_pos
                                                          have q80 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q30)
                                                          have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
                                                          have q82 := RankCircuits.Cash.Proof.preR q27 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q68)
                                                          have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q82 rfl
                                                          let q84 := RankCircuits.Cash.Proof.pre q27 1 q68
                                                          have q85 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q84) q48
                                                          have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q81 q85
                                                          have q87 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q74 q75) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q79 rfl) q86
                                                          have q89 := Grains.Proof.lower _ _ _ q78 (@Grains.Proof.head q27 _ 32 _ (@Grains.Proof.tail _ q27 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                          have q90 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q27 _ 32 _ (@Grains.Proof.tail _ q27 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                          have q91 := Grains.Proof.step _ _ _ q89 q90 8 9 _ 1 _ _ (Grains.Proof.nil q7) rfl
                                                          have q92 := Grains.Proof.step _ _ _ q78 (@Grains.Proof.head q27 _ 32 _ (@Grains.Proof.tail _ q27 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                            (Scale.grain P.s))))) 0 0 _ 32 q68 q18 q91 rfl
                                                          have q93 := Grains.Proof.step _ _ _ q77 (@Grains.Proof.head _ q27 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 1023 q68 q18 q92 rfl
                                                          have q94 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q76 0 0 _ 1023 q84 q18 q93 rfl
                                                          let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                          have q96 := Grains.Proof.repay 1000000 1023 13 q84 q18 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                            ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q84) q95) (Grains.Proof.b_one 1000000 rfl) q94 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                          have q97 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                          have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                            (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                                          have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                            (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q18) rfl
                                                          let q100 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q84
                                                          have q101 := @RankCircuits.Cash.Proof.aj ℝ q4 q100 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q18)
                                                          have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q99 q101
                                                          have q103 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 q97 q102
                                                          have q104 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                          have q105 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q103 q104 (@RankCircuits.Cash.Proof.left0 ℝ _ q100 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q100 _)
                                                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                          have q106 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q105 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q79 rfl) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q47 _ _
                                                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ q100 q47 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q100 q47) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                          have q107 := Grains.Proof.pre_pos _ 9 _ (Grains.Proof.lower _ _ _ q89 q90) Grains.Proof.eps_pos
                                                          have q108 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q107 rfl
                                                          have q109 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q18 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                            (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                            (⟨1, 0, 0⟩) rfl
                                                          have q110 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                            (RankCircuits.Cash.Proof.node q47 q100)) q95
                                                          have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 q110
                                                          have q112 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q106 q108 q111
                                                          have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                          have q117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q116 q20
                                                          have q118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q117 q20
                                                          have q119 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q113 q20
                                                          have q121 := fun (q1 : ¬u ≤ q3) => have q24 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 u rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                            have q66 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q23 q24) (RankCircuits.Cash.Proof.heqMul _ _ _ q51 q59) q65 :);
                                                            have q88 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q66 q87 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q48 _ q63 _
                                                            (@RankCircuits.Cash.Proof.left1 ℝ _ _ q56 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q56 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ q57 q63 q48 _ q63
                                                            (@RankCircuits.Cash.Proof.cLeaf ℝ _ q45 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q63)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q63)) :);
                                                            have q120 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 q112 q119 :); (RankCircuits.Cash.Proof.hfalse q120 :)
                                                          exact Classical.byContradiction q121),_,by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q2 := P.s.l
                                                                                                      let q3 := q2 ^ 2
                                                                                                      let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                      have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast n)
                                                                                                      let q6 : ℝ := Nat.cast q2
                                                                                                      have q7 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)
                                                                                                      have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 1 q7) rfl
                                                                                                      have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6) q8
                                                                                                      have q10 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 n q2) q9
                                                                                                      have q11 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                                                      have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q11) rfl
                                                                                                      have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _
                                                                                                        (@RankCircuits.Cash.Proof.normAtom ℝ q4 q6)) q12
                                                                                                      have q14 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 2) q13
                                                                                                      have q15 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q14 (@RankCircuits.Cash.Proof.normOne ℝ q4)
                                                                                                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                      have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      let q17 := RankCircuits.Cash.Proof.pre q6 2 RankCircuits.Cash.Proof.eps
                                                                                                      have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q19 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                                                                      have q20 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q18 q19
                                                                                                      have q21 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q15 q20
                                                                                                      have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q21 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                                                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                                      have q24 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge n P.s.J le
                                                                                                      have q25 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast P.s.J)
                                                                                                      have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                                        (⟨0, 1, 0⟩) rfl
                                                                                                      have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q25 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q26)
                                                                                                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                      have q28 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                                      have q29 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q28
                                                                                                      have q30 := Grains.Proof.lower _ _ _ q29 (@Grains.Proof.head _ q6 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                        (Scale.grain P.s))))
                                                                                                      have q31 := Grains.Proof.pre_pos _ 1 _ q30 Grains.Proof.eps_pos
                                                                                                      have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q6 _ _ _ 1 q7) rfl
                                                                                                      have q33 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps)
                                                                                                      have q34 := RankCircuits.Cash.Proof.preL (Nat.cast P.s.J) _ _ _ 1 q33
                                                                                                      have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                                      let q36 := RankCircuits.Cash.Proof.pre (Nat.cast P.s.J) 1 (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps)
                                                                                                      have q37 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 1
                                                                                                        (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                                                                                                      have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q35 q37
                                                                                                      have q39 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q27 q24) (Grains.Proof.pos
                                                                                                        (⟨1, 0, 0⟩) _ q31 rfl) q38
                                                                                                      have q40 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                      have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q6 1 (RankCircuits.Cash.Proof.pre
                                                                                                        (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q42 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                                                                      have q43 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q41 q40) q42
                                                                                                      have q44 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                                        ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                                                                                                      have q46 := Grains.Proof.step _ _ _ q29 (@Grains.Proof.head _ q6 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                        (Scale.grain P.s)))) 1 2 _ 1 _ _ (Grains.Proof.nil q6) rfl
                                                                                                      have q47 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q28 1 0 _ 0
                                                                                                        (RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps) q17 q46 rfl
                                                                                                      have q48 := Grains.Proof.repay 1000000 0 0 q36 q17 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                                                                                                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36)) (Grains.Proof.b_one 1000000 rfl) q47 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                      have q49 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                                                      have q50 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q48 q49 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                                                        (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                                      have q52 := fun (q1 : ¬n * q2 ≤ q3) => have q23 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3
                                                                                                        (n * q2) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                                                                        have q45 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q22 q23) q39
                                                                                                        (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q43 q44) :);
                                                                                                        have q51 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q50
                                                                                                        (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) q19)
                                                                                                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ q36 _ _ rfl) q19) :); (RankCircuits.Cash.Proof.hfalse q51 :)
                                                                                                      exact Classical.byContradiction q52),m,route,
    le_add_self.trans ge⟩⟩

namespace Schedule

variable (s : Schedule r)

abbrev first := r.start s.units

/-- Total basket copies. -/
def mass := s.units * stride P

/-- Total bulk: expense/error scale for the execution. -/
def tank := s.mass * r.bulk

theorem mass_le : s.mass ≤ P.s.T^15 := by
  unfold mass stride; (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Scale.T P.s
                       let q3 := q2 ^ 12 * P.s.l
                       let q4 := s.units * q3
                       let q5 := q2 ^ 15
                       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q7 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 s.units q3
                       have q8 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast s.units)
                       have q9 := @RankCircuits.Cash.Rules.castNatMul ℝ q6 (q2 ^ 12 :) P.s.l
                       have q10 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                       let q11 : ℝ := Nat.cast q2
                       have q12 := @RankCircuits.Cash.Proof.preB _ q6 q11 _ _ _ 1 1 q10
                       have q13 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                       have q14 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11)
                       have q15 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q14 q13
                       have q16 := @RankCircuits.Cash.Proof.preB _ q6 q11 _ _ _ 2 1 q10
                       have q17 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                       have q18 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q17
                       have q19 := @RankCircuits.Cash.Proof.preB _ q6 q11 _ _ _ 3 3 q10
                       have q20 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                       have q21 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q18 q20
                       have q22 := @RankCircuits.Cash.Proof.preB _ q6 q11 _ _ _ 6 6 q10
                       have q23 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                       have q24 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q21 q23
                       have q25 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 q2 12) q24
                       let q26 : ℝ := Nat.cast P.s.l
                       let q27 := RankCircuits.Cash.Proof.pre q11 (nat_lit 12) RankCircuits.Cash.Proof.eps
                       have q28 := @RankCircuits.Cash.Proof.preR _ q6 q26 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q27)
                       have q29 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                       have q30 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q26) q29
                       let q31 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast s.units) (nat_lit 1) RankCircuits.Cash.Proof.eps
                       have q32 := @RankCircuits.Cash.Proof.preR _ q6 q11 _ _ _ 12 (@RankCircuits.Cash.Proof.epsR ℝ q6 q31)
                       have q33 := @RankCircuits.Cash.Proof.preR _ q6 q26 _ _ _ 1 q32
                       have q34 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
                       have q35 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q8 (Eq.trans q9 q30) q34
                       let q36 := RankCircuits.Cash.Proof.pre q26 (nat_lit 1) (RankCircuits.Cash.Proof.pre q11 (nat_lit 12) q31)
                       let q37 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q36
                       have q38 := @Eq.trans ℝ (Nat.cast q4) (Nat.cast s.units * Nat.cast q3) q37 q7 q35
                       have q39 := @RankCircuits.Cash.Proof.preB _ q6 q11 _ _ _ 7 7 q10
                       have q40 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                       have q41 := @RankCircuits.Cash.Proof.preB _ q6 q11 _ _ _ 6 1 q10
                       have q42 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                       have q43 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q42
                       have q44 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q43 q40
                       have q45 := @RankCircuits.Cash.Proof.preB _ q6 q11 _ _ _ 14 1 q10
                       have q46 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                       have q47 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q46
                       have q48 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 q2 15) q47
                       let q49 := RankCircuits.Cash.Proof.pre q11 (nat_lit 15) RankCircuits.Cash.Proof.eps
                       let q50 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q49
                       have q51 := @RankCircuits.Cash.Proof.ajs ℝ q6 q50 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q52 := @RankCircuits.Cash.Proof.normAdd _ q6 _ RankCircuits.Cash.Proof.eps _ _ _ q48 (@RankCircuits.Cash.Proof.normOne ℝ q6) q51
                       have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q55 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                       have q56 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q53 q54 q55
                       have q57 := @RankCircuits.Cash.Proof.normNeg _ q6 (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) _ _ q52 q56
                       have q58 := @RankCircuits.Cash.Proof.ajs ℝ q6 q37 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       let q59 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q49
                       have q60 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q37) q59
                       have q61 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q58 q60
                       have q62 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q38 q57 q61
                       let q65 : ℝ := Nat.cast P.s.G
                       have q66 := @RankCircuits.Cash.Proof.preB _ q6 q65 _ _ _ 2 2 q10
                       have q67 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                       have q68 := @RankCircuits.Cash.Proof.preB _ q6 q65 _ _ _ 1 1 q10
                       have q69 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                       have q70 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q65)
                       have q71 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q70 q69
                       have q72 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q71 q67
                       have q73 := @RankCircuits.Cash.Proof.preB _ q6 q65 _ _ _ 4 4 q10
                       have q74 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                       have q75 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q72 q74
                       have q76 := @RankCircuits.Cash.Proof.preB _ q6 q65 _ _ _ 8 1 q10
                       have q77 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                       have q78 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q65) q77
                       have q79 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q6 P.s.G 9) q78
                       have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q81 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q8 q80
                       have q82 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q65 9 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                       have q83 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q79 q81 q82
                       have q84 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge s.units (P.s.G ^ 9 :) (@few P B r s)
                       have q85 := @RankCircuits.Cash.Proof.certify _ q6 _ _ _ _ q83 q84
                       have q86 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q87 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q86
                       have q88 := Grains.Proof.lower _ _ _ q87 (@Grains.Proof.head _ q26 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q89 := Grains.Proof.lower _ _ _ q88 (@Grains.Proof.head q26 _ 32 _ (@Grains.Proof.tail _ q26 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q90 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q26 _ 32 _ (@Grains.Proof.tail _ q26 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q91 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q26 _ 32 _ (@Grains.Proof.tail _ q26 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q92 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q89 q90) (Grains.Proof.head _ _ _ _ q91)
                       have q93 := Grains.Proof.lower _ _ _ q92 (@Grains.Proof.head _ q11 1000000 _ (@Grains.Proof.tail q65 _ 64 _ q91))
                       have q94 := Grains.Proof.pre_pos _ 12 _ q93 Grains.Proof.eps_pos
                       have q95 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q88 q94) rfl
                       have q96 := @RankCircuits.Cash.Proof.preL _ q6 q65 _ _ _ 9 (@RankCircuits.Cash.Proof.epsL ℝ q6 q27)
                       have q97 := @RankCircuits.Cash.Proof.preR _ q6 q26 _ _ _ 1 q96
                       have q98 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 (@Eq.refl Bool true)
                       have q99 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
                       let q100 := RankCircuits.Cash.Proof.pre q65 (nat_lit 9) q27
                       let q101 := RankCircuits.Cash.Proof.pre q26 (nat_lit 1) q100
                       let q102 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q101
                       have q103 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q102
                       have q104 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q99 q98 q103
                       have q105 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q85 q95 q104
                       have q106 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q59
                       have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q108 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q109 := @RankCircuits.Cash.Proof.left1 ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q37 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36) RankCircuits.Cash.Proof.z
                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q107 q108
                       have q110 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q109 q106
                       have q111 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q59) q102
                       have q112 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q110 q111
                       have q114 := Grains.Proof.step _ _ _ q92 (@Grains.Proof.head _ q11 1000000 _ (@Grains.Proof.tail q65 _ 64 _ q91)) 12 15 _ 3 _ _ (Grains.Proof.nil q11) rfl
                       have q115 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q89 q90) (Grains.Proof.head _ _ _ _ q91) 0 0 _ 3000000 q27 q49 q114 rfl
                       have q116 := Grains.Proof.step _ _ _ q89 q90 9 0 _ 191999991 q27 q49 q115 rfl
                       have q117 := Grains.Proof.step _ _ _ q88 (@Grains.Proof.head q26 _ 32 _ (@Grains.Proof.tail _ q26 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 6143999712 q100 q49 q116 rfl
                       have q118 := Grains.Proof.step _ _ _ q87 (@Grains.Proof.head _ q26 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 196607990783 q100 q49 q117 rfl
                       have q119 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q86 0 0 _ 196607990783 q101 q49 q118 rfl
                       let q120 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000, d := nat_lit 0 } q101
                       have q121 := Grains.Proof.repay 1000000 196607990783 13 q101 q49 (RankCircuits.Cash.Proof.node q50 q120) (Grains.Proof.b_one 1000000 rfl) q119 (@Eq.refl Bool true) (@RankCircuits.Cash.Proof.ajs ℝ q6 q120 q50)
                       have q122 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q123 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q49) rfl
                       have q124 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q101) (@Eq.refl Bool true)
                       let q125 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 999999999999999999999999999999999999999999999999999999999999999999999999999999 } q49
                       let q126 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q101
                       have q127 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q123 q124 (@RankCircuits.Cash.Proof.aj ℝ q6 q125 q126)
                       have q128 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q121 q122 q127
                       have q129 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                       have q130 := @RankCircuits.Cash.Proof.ajs ℝ q6 q125 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q131 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q125) q126
                       have q132 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q130 q131
                       have q133 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q128 q129 q132
                       have q134 := Grains.Proof.pre_pos _ 15 _ q93 Grains.Proof.eps_pos
                       have q135 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q134 rfl
                       have q136 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q50
                       have q137 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q49 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                       have q138 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q137 q136
                       have q139 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q50) q126
                       have q140 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ q138 q139
                       have q141 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q133 q135 q140
                       have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q144 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q142 q143 q55
                       have q145 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q146 := @RankCircuits.Cash.Proof.both ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q59) q102 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                         ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q50) q126 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q144 q145 q55
                       have q148 := fun (q1 : ¬q4 ≤ q5) => have q63 := (@RankCircuits.Cash.Proof.sendGap ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) q5 q4 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q64 := (@RankCircuits.Cash.Proof.certify ℝ q6 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (Nat.cast q5) RankCircuits.Cash.Proof.eps) (Nat.cast q4) (RankCircuits.Cash.Proof.node
                         (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q37) q59) q62 q63 :);
                         have q113 := (@RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q64 q105 q112 :);
                         have q147 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q141 q146 :); (@RankCircuits.Cash.Proof.hfalse _ q6 q147 :)
                       exact Classical.byContradiction q148)

theorem mass_ge : P.s.T^12 ≤ s.mass := by
  unfold mass stride; (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Scale.T P.s ^ 12
                       let q3 := s.units * (q2 * P.s.l)
                       let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast s.units)
                       have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                       let q7 : ℝ := Nat.cast P.s.G
                       have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                       have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
                       have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 4 q6) rfl
                       have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) q11
                       have q13 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 P.s.G 8) q12
                       have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q7 8 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q14) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q16 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (P.s.G ^ 8 :) s.units (@large P B r s)
                       have q17 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q17
                       have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
                       have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q22))
                       have q25 := Grains.Proof.pre_pos _ 12 _ q24 Grains.Proof.eps_pos
                       have q26 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q19 q25) rfl
                       let q27 : ℝ := Nat.cast (Scale.T P.s)
                       let q28 := RankCircuits.Cash.Proof.pre q27 12 RankCircuits.Cash.Proof.eps
                       have q29 := RankCircuits.Cash.Proof.preL q7 _ _ _ 8 (@RankCircuits.Cash.Proof.epsL ℝ q4 q28)
                       have q30 := RankCircuits.Cash.Proof.preR (Nat.cast P.s.l) _ _ _ 1 q29
                       have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 (@Eq.refl Bool true)
                       have q32 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast s.units) 1 RankCircuits.Cash.Proof.eps)
                       have q33 := RankCircuits.Cash.Proof.preR (Nat.cast P.s.l) _ _ _ 1 (RankCircuits.Cash.Proof.preR q27 _ _ _ 12 q32)
                       have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
                       have q35 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q34 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q15 q16) q26 q35
                       have q37 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.T P.s) 12
                       have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q27 _ _ _ 2 1 q6) rfl
                       have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q27 _ _ _ 1 1 q6) rfl
                       have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q27 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q27)) q39
                       have q41 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q27) q38
                       have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q27 _ _ _ 3 3 q6) rfl
                       have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q27 _ _ _ 6 6 q6) rfl
                       have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q43 q44
                       have q46 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 q2 P.s.l
                       have q47 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast P.s.l)
                       have q48 := RankCircuits.Cash.Proof.preR (Nat.cast P.s.l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q28)
                       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                       have q50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q37 q45) q47 q49
                       have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q5 (Eq.trans q46 q50) q34
                       have q52 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ _ _ _) q51
                       have q53 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q52 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q55 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                       have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 (RankCircuits.Cash.Proof.pre q27 12 (RankCircuits.Cash.Proof.pre (Nat.cast s.units) 1 RankCircuits.Cash.Proof.eps)))
                         (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 q56 q55
                       have q58 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q53 q57
                       have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q37 q45) q58 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                       have q61 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q62 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
                       have q63 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q56 q61) q62
                       let q64 := RankCircuits.Cash.Proof.pre q7 8 q28
                       let q65 := RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 1 q64
                       have q66 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28))
                         (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                       have q68 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ q27 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q22)) 12 12 _ 0 _ _ (Grains.Proof.nil q27) rfl
                       have q69 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 0 0 _ 0 q28 q28 q68 rfl
                       have q70 := Grains.Proof.step _ _ _ q20 q21 0 8 _ 8 q28 q28 q69 rfl
                       have q71 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 256 q28 q64 q70 rfl
                       have q72 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 1 _ 8193 q28 q64 q71 rfl
                       have q73 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q17 0 0 _ 8193 q28 q65 q72 rfl
                       have q74 := Grains.Proof.repay 1000000 8193 13 q28 q65 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q28)
                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65)) (Grains.Proof.b_one 1000000 rfl) q73 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q75 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                       have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q28) rfl
                       have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q65) rfl
                       have q78 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q65)
                       have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q78
                       have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q74 q75 q79
                       have q81 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                       have q82 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q80 q81 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       have q83 := Grains.Proof.pre_pos _ 8 _ (Grains.Proof.lower _ _ _ q20 q21) q25
                       have q84 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
                         (Grains.Proof.pre_pos _ 1 _ q19 q83) rfl
                       have q85 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q65 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                       have q86 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28))
                         (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
                       have q87 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q82 q84 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q85 q86)
                       have q89 := fun (q1 : ¬q2 ≤ q3) => have q60 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                         have q67 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q36 (RankCircuits.Cash.Proof.certify _ _ _ _ q59 q60) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q63 q66) :);
                         have q88 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 q87 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) q55)
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true)) q55) :); (RankCircuits.Cash.Proof.hfalse q88 :)
                       exact Classical.byContradiction q89)

theorem tank_ge : (P.s.T : ℝ)^12 ≤ s.tank := by
  unfold tank
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Scale.T P.s)
   let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (mass s))
   have q5 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 12
   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
   have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q6) rfl
   have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q7
   have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q6) rfl
   have q10 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q9
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q6) rfl
   have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q11
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q6) rfl
   have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q5 q14) q15
   have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q16 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q18 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s ^ 12 :) (mass s) (@mass_ge P B r s)
   have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q3 (mass s))
   have q20 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Basket.bulk r.toBasket)
   have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q21
   have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q20 q22 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 (@bulk_one P B r)
   have q25 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 RankCircuits.Cash.Proof.eps)
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q25 rfl
   have q27 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps)
   have q28 := RankCircuits.Cash.Proof.preL (Nat.cast (mass s)) _ _ _ 1 q27
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
     (Nat.cast (mass s)) 1 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps)))
   have q31 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q26 q29 q30
   have q32 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q19 q24 q31
   have q33 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q4 q20 q29
   have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
     (mass s)) 1 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps)))
   have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 (RankCircuits.Cash.Proof.normNeg _ _ _ q33 q34) q35
   have q40 := fun (q1 : (¬q2 ^ 12 ≤ Nat.cast (mass s) * Basket.bulk r.toBasket :)) => have q37 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q38 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q32 q37 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q34 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q39 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q17 q18) q38 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q39 :)
   exact Classical.byContradiction q40)

theorem tank_le : s.tank ≤ (P.s.T : ℝ)^20 := by
  unfold tank
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Scale.T P.s)
   have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
   have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
   have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
   have q11 := Grains.Proof.pre_pos _ 15 _ q10 Grains.Proof.eps_pos
   have q12 := Grains.Proof.pre_pos _ 2 _ q10 Grains.Proof.eps_pos
   let q13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast (mass s))
   have q15 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Basket.bulk r.toBasket)
   have q16 := @RankCircuits.Cash.Proof.epsL ℝ q13 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps)
   have q17 := RankCircuits.Cash.Proof.preL (Nat.cast (mass s)) _ _ _ 1 q16
   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q14 q15 q18
   have q20 := @RankCircuits.Cash.Proof.epsL ℝ q13 RankCircuits.Cash.Proof.eps
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q20) rfl
   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q21
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q20) rfl
   have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q20) rfl
   have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q25
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q20) rfl
   have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q20) rfl
   have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 (RankCircuits.Cash.Proof.normNeg _ _ _ q30 q31) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q34 := @RankCircuits.Cash.Rules.natNonneg ℝ q13 (mass s)
   have q35 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q34
   have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps))
   have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q36) q37
   have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 (@bulk_high P B r)
   have q40 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 RankCircuits.Cash.Proof.eps)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 2 q40) rfl
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
   have q43 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps)))
   have q44 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q41 q42 q43
   have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q35 q39 q44
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 18 q20) rfl
   have q48 := @RankCircuits.Cash.Proof.epsL ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 RankCircuits.Cash.Proof.eps)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 2 q48) rfl
   have q50 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2
     (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 RankCircuits.Cash.Proof.eps)))
   have q51 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q47 q49 q50
   have q53 := @RankCircuits.Cash.Rules.castNatPow ℝ q13 (Scale.T P.s) 15
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q20) rfl
   have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 2 _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 1 q20) rfl)) q54
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q20) rfl
   have q57 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q56
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q20) rfl
   have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q58
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q20) rfl
   have q61 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q59 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q60
   have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (mass s)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @RankCircuits.Cash.Proof.ajs ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
     (mass s)) 1 RankCircuits.Cash.Proof.eps))
   have q64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q53 q61) (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q62) q63
   have q65 := @RankCircuits.Cash.Proof.sendCmp ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (mass s) (Scale.T P.s ^ 15 :) (@mass_le P B r s)
   have q67 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 3 q20) rfl
   have q70 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q68 q69 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q72 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 3 _ 3 _ _ (Grains.Proof.nil q2) rfl
   let q73 := RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps
   have q74 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 3000000 RankCircuits.Cash.Proof.eps q73 q72 rfl
   have q75 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 192000000 RankCircuits.Cash.Proof.eps q73 q74 rfl
   have q76 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 6144000000 RankCircuits.Cash.Proof.eps q73 q75 rfl
   have q77 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 196608000000 RankCircuits.Cash.Proof.eps q73 q76 rfl
   have q78 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 196608000000 RankCircuits.Cash.Proof.eps q73 q77 rfl
   have q79 := Grains.Proof.repay 1000000 196608000000 13 RankCircuits.Cash.Proof.eps q73 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73)) (Grains.Proof.b_one 1000000 rfl) q78 rfl
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q80 := @RankCircuits.Cash.Proof.hpos ℝ q13 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) q20 rfl
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q13 q73) rfl
   have q83 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q73)
   have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83
   have q85 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q79 q80 q84
   have q86 := Grains.Proof.pre_pos _ 3 _ q10 Grains.Proof.eps_pos
   have q87 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q86 rfl
   have q88 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q73 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q89 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73)
   have q90 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q85 q87 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q88 q89)
   have q92 := fun (q1 : (¬Nat.cast (mass s) * Basket.bulk r.toBasket ≤ q2 ^ 20 :)) => have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q46 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q33 q45 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q52 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q12 rfl) q46 q51 :); have q66 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q52
     (RankCircuits.Cash.Proof.certify _ _ _ _ q64 q65) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q71 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q66 q70 :); have q91 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q71 q90
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q73 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q91 :)
   exact Classical.byContradiction q92)

theorem dues : s.mass • r.lots ≤ s.last := by
  rw [mass,mul_smul]; exact s.due

theorem forces_step : 0 < s.units := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                         have q3 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q2
                                         have q4 := Grains.Proof.lower _ _ _ q3 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                         have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                         have q6 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                         have q7 := Grains.Proof.pre_pos _ 8 _ (Grains.Proof.lower _ _ _ q5 q6) Grains.Proof.eps_pos
                                         let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Nat.cast s.units)
                                         have q10 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
                                         let q11 : ℝ := Nat.cast P.s.G
                                         have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 1 1 q10) rfl
                                         have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q12
                                         have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 2 q10) rfl
                                         have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                                         have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 4 4 q10) rfl
                                         have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                         have q18 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q8 P.s.G 8) q17
                                         have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre q11 8 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q9 (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q19) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                         have q21 := @RankCircuits.Cash.Proof.sendCmp ℝ q8 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (P.s.G ^ 8 :) s.units (@large P B r s)
                                         have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 (RankCircuits.Cash.Proof.pre (Nat.cast s.units) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q24 := @RankCircuits.Cash.Proof.azl ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast s.units) 1 RankCircuits.Cash.Proof.eps))
                                         have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q8) (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q23) q24
                                         have q27 := @RankCircuits.Cash.Proof.epsR ℝ q8 (RankCircuits.Cash.Proof.pre q11 8 RankCircuits.Cash.Proof.eps)
                                         have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q27 rfl
                                         have q30 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                         have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q33 := fun (q1 : ¬0 < s.units) => have q22 := (@RankCircuits.Cash.Proof.sendCmp ℝ q8 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge s.units 0
                                           (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q26 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q20 q21) (RankCircuits.Cash.Proof.certify _ _ _ _ q25 q22)
                                           (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q29 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos
                                           (⟨1, 0, 0⟩) _ q7 rfl) q26 q28 :); have q32 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q29 q30 q31 :); (RankCircuits.Cash.Proof.hfalse q32 :)
                                         exact Classical.byContradiction q33)

theorem on : B.On s.first :=
  (((r.unload_on _).copies _).add ((r.unload_on _).copies _)).add
    ((((r.demand_on.copies _).sub r.deficit_le).copies _).copies _)

theorem fuel : s.units • r.injection ≤ s.mass • r.demand := by
  rw [mass,stride,mul_smul,mul_smul]
  exact nsmul_le_nsmul_right (nsmul_le_nsmul_right r.deficit_le _) _

theorem card : s.first.card ≤ P.s.T^25 := by
  have f := Multiset.card_le_card s.fuel
  unfold first start seed stride
  rw [Multiset.card_add,Multiset.card_add,Multiset.card_nsmul,Multiset.card_nsmul]
  refine (add_le_add le_rfl f).trans ?_
  rw [Multiset.card_nsmul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.T P.s
   let q3 := q2 ^ 12 * P.s.l
   let q4 := Multiset.card (unload r false)
   let q5 := q3 * q4
   let q6 := Multiset.card (unload r true)
   let q7 := q3 * q6
   let q8 := q5 + q7
   let q9 := mass s
   let q10 := Multiset.card (demand r)
   let q11 := q8 + q9 * q10
   let q12 := q2 ^ 25
   let q13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q14 := @RankCircuits.Cash.Rules.castNatAdd ℝ q13 q8 (q9 * q10)
   have q15 := @RankCircuits.Cash.Rules.castNatMul ℝ q13 (q2 ^ 12 :) P.s.l
   have q16 := @RankCircuits.Cash.Proof.epsL ℝ q13 RankCircuits.Cash.Proof.eps
   let q17 : ℝ := Nat.cast q2
   have q18 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 1 1 q16
   have q19 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := @RankCircuits.Cash.Proof.normPowOne _ q13 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q13 q17)
   have q21 := @RankCircuits.Cash.Proof.powDouble _ q13 _ _ _ _ q20 q19
   have q22 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 2 1 q16
   have q23 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
   have q24 := @RankCircuits.Cash.Proof.powSucc _ q13 _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q17) q23
   have q25 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 3 3 q16
   have q26 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   have q27 := @RankCircuits.Cash.Proof.powDouble _ q13 _ _ _ _ q24 q26
   have q28 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 6 6 q16
   have q29 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := @RankCircuits.Cash.Proof.powDouble _ q13 _ _ _ _ q27 q29
   have q31 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q13 q2 12) q30
   let q32 : ℝ := Nat.cast P.s.l
   have q33 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre q17 12 RankCircuits.Cash.Proof.eps)
   have q34 := @RankCircuits.Cash.Proof.preR _ q13 q32 _ _ _ 1 q33
   have q35 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   have q36 := @RankCircuits.Cash.Proof.normMul _ q13 _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q32) q35
   have q37 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast q4)
   let q38 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q4) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q39 := @RankCircuits.Cash.Proof.preL _ q13 q17 _ _ _ 12 (@RankCircuits.Cash.Proof.epsL ℝ q13 q38)
   have q40 := @RankCircuits.Cash.Proof.preL _ q13 q32 _ _ _ 1 q39
   have q41 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 (@Eq.refl Bool true)
   have q42 := @RankCircuits.Cash.Proof.normMul _ q13 _ _ _ _ _ (Eq.trans q15 q36) q37 q41
   let q43 := RankCircuits.Cash.Proof.pre q32 (nat_lit 1) (RankCircuits.Cash.Proof.pre q17 (nat_lit 12) q38)
   let q44 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q43
   have q45 := @Eq.trans ℝ (Nat.cast q5) (Nat.cast q3 * Nat.cast q4) q44 (@RankCircuits.Cash.Rules.castNatMul ℝ q13 q3 q4) q42
   have q46 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast q6)
   let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q6) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q48 := @RankCircuits.Cash.Proof.preL _ q13 q17 _ _ _ 12 (@RankCircuits.Cash.Proof.epsL ℝ q13 q47)
   have q49 := @RankCircuits.Cash.Proof.preL _ q13 q32 _ _ _ 1 q48
   have q50 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
   have q51 := @RankCircuits.Cash.Proof.normMul _ q13 _ _ _ _ _ (Eq.trans q15 q36) q46 q50
   let q52 := RankCircuits.Cash.Proof.pre q32 (nat_lit 1) (RankCircuits.Cash.Proof.pre q17 (nat_lit 12) q47)
   let q53 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q52
   have q54 := @Eq.trans ℝ (Nat.cast q7) (Nat.cast q3 * Nat.cast q6) q53 (@RankCircuits.Cash.Rules.castNatMul ℝ q13 q3 q6) q51
   have q55 := @RankCircuits.Cash.Proof.normAdd ℝ q13 (Nat.cast q5) (Nat.cast q7) q44 q53 (RankCircuits.Cash.Proof.node q44 q53) q45 q54 (@RankCircuits.Cash.Proof.aj ℝ q13 q44 q53)
   have q56 := @Eq.trans ℝ (Nat.cast q8) (Nat.cast q5 + Nat.cast q7) (RankCircuits.Cash.Proof.node q44 q53) (@RankCircuits.Cash.Rules.castNatAdd ℝ q13 q5 q7) q55
   have q57 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast q9)
   have q58 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast q10)
   let q59 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q10) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q60 := @RankCircuits.Cash.Proof.preL _ q13 (Nat.cast q9) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q13 q59)
   have q61 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := @RankCircuits.Cash.Proof.normMul _ q13 _ _ _ _ _ q57 q58 q61
   have q63 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q13 q9 q10) q62
   let q64 := RankCircuits.Cash.Proof.pre (Nat.cast q9) (nat_lit 1) q59
   let q65 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q64
   let q66 := RankCircuits.Cash.Proof.node q65 q53
   have q67 := @RankCircuits.Cash.Proof.left1 _ q13 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q13 q53 q65) (@RankCircuits.Cash.Proof.aj ℝ q13 q44 q66)
   have q68 := @RankCircuits.Cash.Proof.normAdd _ q13 _ _ _ _ _ q56 q63 q67
   have q69 := @Eq.trans ℝ (Nat.cast q11) (Nat.cast q8 + Nat.cast (q9 * q10)) (RankCircuits.Cash.Proof.node q44 q66) q14 q68
   have q70 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 24 1 q16
   have q71 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q72 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 12 12 q16
   have q73 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   have q74 := @RankCircuits.Cash.Proof.powDouble _ q13 _ _ _ _ q30 q73
   have q75 := @RankCircuits.Cash.Proof.powSucc _ q13 _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q17) q71
   have q76 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q13 q2 25) q75
   let q77 := RankCircuits.Cash.Proof.pre q17 (nat_lit 25) RankCircuits.Cash.Proof.eps
   let q78 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q77
   have q79 := @RankCircuits.Cash.Proof.ajs ℝ q13 q78 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q80 := @RankCircuits.Cash.Proof.normAdd _ q13 _ RankCircuits.Cash.Proof.eps _ _ _ q76 (@RankCircuits.Cash.Proof.normOne ℝ q13) q79
   have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := @RankCircuits.Cash.Proof.azl ℝ q13 RankCircuits.Cash.Proof.z
   have q84 := @RankCircuits.Cash.Proof.both _ q13 _ _ _ _ _ _ _ q81 q82 q83
   have q85 := @RankCircuits.Cash.Proof.normNeg _ q13 (RankCircuits.Cash.Proof.node (Nat.cast q12) RankCircuits.Cash.Proof.eps) _ _ q80 q84
   have q86 := @RankCircuits.Cash.Proof.ajs ℝ q13 q44 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   let q87 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q44
   let q88 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q77
   have q89 := @RankCircuits.Cash.Proof.right0 _ q13 _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.aj ℝ q13 q87 q88)
   have q90 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.node q87 q88) q66
   have q91 := @RankCircuits.Cash.Proof.left0 _ q13 _ _ _ _ _ q89 q90
   have q92 := @RankCircuits.Cash.Proof.normSub _ q13 _ _ _ _ _ q69 q85 q91
   have q95 := @RankCircuits.Cash.Proof.sendCmp ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q4 (q2 ^ 2 :) (@unload_card P B r false)
   have q96 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q13 q2 2) q21
   have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @RankCircuits.Cash.Proof.normNeg ℝ q13 (Nat.cast q4) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38) q37 q97
   let q99 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre q17 (nat_lit 2) RankCircuits.Cash.Proof.eps)
   have q100 := @RankCircuits.Cash.Proof.aj ℝ q13 q99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
   have q101 := @RankCircuits.Cash.Proof.normSub _ q13 _ _ _ _ _ q96 q98 q100
   have q102 := @RankCircuits.Cash.Proof.certify _ q13 _ _ _ _ q101 q95
   have q103 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q104 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q103
   have q105 := Grains.Proof.lower _ _ _ q104 (@Grains.Proof.head _ q32 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q106 := Grains.Proof.lower _ _ _ q105 (@Grains.Proof.head q32 _ 32 _ (@Grains.Proof.tail _ q32 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q107 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q32 _ 32 _ (@Grains.Proof.tail _ q32 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q108 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q32 _ 32 _ (@Grains.Proof.tail _ q32 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q109 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q106 q107) (Grains.Proof.head _ _ _ _ q108)
   have q110 := Grains.Proof.lower _ _ _ q109 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q108))
   have q111 := Grains.Proof.pre_pos _ 12 _ q110 Grains.Proof.eps_pos
   have q112 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q105 q111) rfl
   have q113 := @RankCircuits.Cash.Proof.preR ℝ q13 q17 q38 RankCircuits.Cash.Proof.eps q38 12 (@RankCircuits.Cash.Proof.epsR ℝ q13 q38)
   have q114 := @RankCircuits.Cash.Proof.preR ℝ q13 q32 q38 (RankCircuits.Cash.Proof.pre q17 12 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q17 12 q38) 1 q113
   have q115 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q114 (@Eq.refl Bool true)
   have q116 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 2 12 q16
   have q117 := @RankCircuits.Cash.Proof.preR _ q13 q32 _ _ _ 1 q116
   have q118 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   let q119 := RankCircuits.Cash.Proof.pre q17 (nat_lit 14) RankCircuits.Cash.Proof.eps
   let q120 := RankCircuits.Cash.Proof.pre q32 (nat_lit 1) q119
   let q121 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q120
   have q122 := @RankCircuits.Cash.Proof.ajs ℝ q13 q121 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
   have q123 := @RankCircuits.Cash.Proof.mulL _ q13 _ _ _ _ _ _ q118 q115 q122
   have q124 := @RankCircuits.Cash.Proof.hmul _ q13 _ _ _ _ _ q102 q112 q123
   have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @RankCircuits.Cash.Proof.azr ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q127 := @RankCircuits.Cash.Proof.left1 ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q44 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q125 q126
   let q128 := RankCircuits.Cash.Proof.node q88 q121
   have q129 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128
   have q130 := @RankCircuits.Cash.Proof.both _ q13 _ _ _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.aj ℝ q13 q88 q121) q129
   have q131 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q128) q66
   have q132 := @RankCircuits.Cash.Proof.left0 _ q13 _ _ _ _ _ q130 q131
   have q134 := @RankCircuits.Cash.Proof.sendCmp ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q6 (q2 ^ 2 :) (@unload_card P B r true)
   have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q136 := @RankCircuits.Cash.Proof.normNeg ℝ q13 (Nat.cast q6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q46 q135
   have q137 := @RankCircuits.Cash.Proof.aj ℝ q13 q99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   have q138 := @RankCircuits.Cash.Proof.normSub _ q13 _ _ _ _ _ q96 q136 q137
   have q139 := @RankCircuits.Cash.Proof.certify _ q13 _ _ _ _ q138 q134
   have q140 := @RankCircuits.Cash.Proof.preR ℝ q13 q17 q47 RankCircuits.Cash.Proof.eps q47 12 (@RankCircuits.Cash.Proof.epsR ℝ q13 q47)
   have q141 := @RankCircuits.Cash.Proof.preR ℝ q13 q32 q47 (RankCircuits.Cash.Proof.pre q17 12 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q17 12 q47) 1 q140
   have q142 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q141 (@Eq.refl Bool true)
   have q143 := @RankCircuits.Cash.Proof.aj ℝ q13 q121 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
   have q144 := @RankCircuits.Cash.Proof.mulL _ q13 _ _ _ _ _ _ q118 q142 q143
   have q145 := @RankCircuits.Cash.Proof.hmul _ q13 _ _ _ _ _ q139 q112 q144
   have q146 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q120 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q147 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q120
   have q148 := @RankCircuits.Cash.Proof.left1 _ q13 _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.aj ℝ q13 q88 q147)
   let q149 := RankCircuits.Cash.Proof.node q88 q147
   have q150 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149
   have q151 := @RankCircuits.Cash.Proof.left1 _ q13 _ _ _ _ _ q148 q150
   have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := @RankCircuits.Cash.Proof.left1 ℝ q13 q65 q53 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52) RankCircuits.Cash.Proof.z q65 q152 (@RankCircuits.Cash.Proof.azr ℝ q13 q65)
   have q154 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q149) q65
   have q155 := @RankCircuits.Cash.Proof.both _ q13 _ _ _ _ _ _ _ q151 q153 q154
   have q157 := @RankCircuits.Cash.Proof.normNeg _ q13 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q13) q83
   let q158 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q9) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q159 := @RankCircuits.Cash.Proof.azr ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q158)
   have q160 := @RankCircuits.Cash.Proof.normSub _ q13 _ _ _ _ _ q57 q157 q159
   have q161 := @RankCircuits.Cash.Proof.certify _ q13 RankCircuits.Cash.Proof.Kind.ge _ _ _ q160 (@RankCircuits.Cash.Rules.natNonneg ℝ q13 q9)
   have q162 := @RankCircuits.Cash.Proof.sendCmp ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q10 (q2 ^ 3 :) (@demand_card P B r)
   have q163 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q13 q2 3) q24
   have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q165 := @RankCircuits.Cash.Proof.normNeg _ q13 _ _ _ q58 q164
   have q166 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q17 3 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
   have q167 := @RankCircuits.Cash.Proof.normSub _ q13 _ _ _ _ _ q163 q165 q166
   have q168 := @RankCircuits.Cash.Proof.certify _ q13 _ _ _ _ q167 q162
   have q169 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q60 rfl
   have q170 := @RankCircuits.Cash.Proof.preR _ q13 q17 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q13 q158)
   have q171 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
   let q172 := RankCircuits.Cash.Proof.pre q17 (nat_lit 3) q158
   let q173 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q64
   have q174 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q172) q173
   have q175 := @RankCircuits.Cash.Proof.mulR _ q13 _ _ _ _ _ _ q171 q169 q174
   have q176 := @RankCircuits.Cash.Proof.hmul _ q13 _ _ _ _ _ q161 q168 q175
   have q177 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 7 7 q16
   have q178 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
   have q179 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 6 1 q16
   have q180 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q179 rfl
   have q181 := @RankCircuits.Cash.Proof.powSucc _ q13 _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q17) q180
   have q182 := @RankCircuits.Cash.Proof.powDouble _ q13 _ _ _ _ q181 q178
   have q183 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 14 1 q16
   have q184 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
   have q185 := @RankCircuits.Cash.Proof.powSucc _ q13 _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q17) q184
   have q186 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q13 q2 15) q185
   have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q188 := @RankCircuits.Cash.Proof.normNeg _ q13 _ _ _ q57 q187
   have q189 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q17 15 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q158)
   have q190 := @RankCircuits.Cash.Proof.normSub _ q13 _ _ _ _ _ q186 q188 q189
   have q191 := @RankCircuits.Cash.Proof.sendCmp ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q9 (q2 ^ 15 :) (@mass_le P B r s)
   have q192 := @RankCircuits.Cash.Proof.certify _ q13 _ _ _ _ q190 q191
   have q193 := Grains.Proof.pre_pos _ 3 _ q110 Grains.Proof.eps_pos
   have q194 := @RankCircuits.Cash.Proof.preB _ q13 q17 _ _ _ 15 3 q16
   have q195 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
   have q196 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q170 rfl
   let q197 := RankCircuits.Cash.Proof.pre q17 (nat_lit 18) RankCircuits.Cash.Proof.eps
   let q198 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q197
   have q199 := @RankCircuits.Cash.Proof.aj ℝ q13 q198 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q172)
   have q200 := @RankCircuits.Cash.Proof.mulL _ q13 _ _ _ _ _ _ q195 q196 q199
   have q201 := @RankCircuits.Cash.Proof.hmul _ q13 _ _ _ _ _ q192 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q193 rfl) q200
   have q202 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q203 := @RankCircuits.Cash.Proof.right1 ℝ q13 q198 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q172) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q172) RankCircuits.Cash.Proof.z q198 q202 (@RankCircuits.Cash.Proof.azr ℝ q13 q198)
   have q204 := @RankCircuits.Cash.Proof.left0 _ q13 _ _ _ _ _ q203 (@RankCircuits.Cash.Proof.aj ℝ q13 q198 q173)
   have q205 := @RankCircuits.Cash.Proof.hadd _ q13 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q176 q201 q204
   have q206 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q207 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q198
   let q208 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q198
   have q209 := @RankCircuits.Cash.Proof.left0 _ q13 _ _ _ _ _ q207 (@RankCircuits.Cash.Proof.aj ℝ q13 q208 q149)
   have q210 := @RankCircuits.Cash.Proof.azr ℝ q13 (RankCircuits.Cash.Proof.node q208 q149)
   have q211 := @RankCircuits.Cash.Proof.both _ q13 _ _ _ _ _ _ _ q209 q206 q210
   have q213 := Grains.Proof.step _ _ _ q109 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q108)) 18 25 _ 7 _ _ (Grains.Proof.nil q17) rfl
   have q214 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q106 q107) (Grains.Proof.head _ _ _ _ q108) 0 0 _ 7000000 q197 q77 q213 rfl
   have q215 := Grains.Proof.step _ _ _ q106 q107 0 0 _ 448000000 q197 q77 q214 rfl
   have q216 := Grains.Proof.step _ _ _ q105 (@Grains.Proof.head q32 _ 32 _ (@Grains.Proof.tail _ q32 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 14336000000 q197 q77 q215 rfl
   have q217 := Grains.Proof.step _ _ _ q104 (@Grains.Proof.head _ q32 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 458752000000 q197 q77 q216 rfl
   have q218 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q103 0 0 _ 458752000000 q197 q77 q217 rfl
   let q219 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000, d := nat_lit 0 } q197
   have q220 := Grains.Proof.repay 1000000 458752000000 13 q197 q77 (RankCircuits.Cash.Proof.node q219 q78) (Grains.Proof.b_one 1000000 rfl) q218 (@Eq.refl Bool true) (@RankCircuits.Cash.Proof.aj ℝ q13 q219 q78)
   have q221 := @RankCircuits.Cash.Proof.hpos ℝ q13 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q222 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q197) rfl
   have q223 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q77) rfl
   let q224 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q197
   have q225 := @RankCircuits.Cash.Proof.aj ℝ q13 q224 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q77)
   have q226 := @RankCircuits.Cash.Proof.mulL _ q13 _ _ _ _ _ _ q222 q223 q225
   have q227 := @RankCircuits.Cash.Proof.hmul _ q13 _ _ _ _ _ q220 q221 q226
   have q228 := Grains.Proof.step _ _ _ q109 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q108)) 14 25 _ 11 _ _ (Grains.Proof.nil q17) rfl
   have q229 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q106 q107) (Grains.Proof.head _ _ _ _ q108) 0 0 _ 11000000 q119 q77 q228 rfl
   have q230 := Grains.Proof.step _ _ _ q106 q107 0 0 _ 704000000 q119 q77 q229 rfl
   have q231 := Grains.Proof.step _ _ _ q105 (@Grains.Proof.head q32 _ 32 _ (@Grains.Proof.tail _ q32 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 22528000000 q119 q77 q230 rfl
   have q232 := Grains.Proof.step _ _ _ q104 (@Grains.Proof.head _ q32 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 720895999999 q119 q77 q231 rfl
   have q233 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q103 0 0 _ 720895999999 q120 q77 q232 rfl
   let q234 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000, d := nat_lit 0 } q120
   have q235 := Grains.Proof.repay 1000000 720895999999 13 q120 q77 (RankCircuits.Cash.Proof.node q78 q234) (Grains.Proof.b_one 1000000 rfl) q233 (@Eq.refl Bool true) (@RankCircuits.Cash.Proof.ajs ℝ q13 q234 q78)
   have q236 := @RankCircuits.Cash.Proof.hpos ℝ q13 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q237 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q77) rfl
   have q238 := @RankCircuits.Cash.Proof.mLeaf _ q13 _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q120) (@Eq.refl Bool true)
   let q239 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q120
   have q240 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q77) q239
   have q241 := @RankCircuits.Cash.Proof.mulL _ q13 _ _ _ _ _ _ q237 q238 q240
   have q242 := @RankCircuits.Cash.Proof.hmul _ q13 _ _ _ _ _ q235 q236 q241
   have q243 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q77 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q244 := RankCircuits.Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 999999999999999999999999999999999999999999999999999999999999999999999999999999 } q77
   have q245 := @RankCircuits.Cash.Proof.right0 _ q13 _ _ _ _ _ q243 (@RankCircuits.Cash.Proof.aj ℝ q13 q244 q239)
   let q246 := RankCircuits.Cash.Proof.node q244 q239
   have q247 := @RankCircuits.Cash.Proof.left1 _ q13 _ _ _ _ _ q245 (@RankCircuits.Cash.Proof.aj ℝ q13 q224 q246)
   have q248 := @RankCircuits.Cash.Proof.hadd _ q13 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q227 q242 q247
   have q249 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q250 := @RankCircuits.Cash.Proof.ajs ℝ q13 q224 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   let q251 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q224
   have q252 := @RankCircuits.Cash.Proof.left0 _ q13 _ _ _ _ _ q250 (@RankCircuits.Cash.Proof.aj ℝ q13 q251 q246)
   have q253 := @RankCircuits.Cash.Proof.hadd _ q13 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q248 q249 q252
   have q254 := Grains.Proof.pre_pos _ 25 _ q110 Grains.Proof.eps_pos
   have q255 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q254 rfl
   have q256 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q77 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q257 := @RankCircuits.Cash.Proof.left0 _ q13 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.aj ℝ q13 q78 q239)
   have q258 := @RankCircuits.Cash.Proof.aj ℝ q13 q251 (RankCircuits.Cash.Proof.node q78 q239)
   have q259 := @RankCircuits.Cash.Proof.left1 _ q13 _ _ _ _ _ q257 q258
   have q260 := @RankCircuits.Cash.Proof.hadd _ q13 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q253 q255 q259
   have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q263 := @RankCircuits.Cash.Proof.both _ q13 _ _ _ _ _ _ _ q261 q262 q83
   have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 q120 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q266 := @RankCircuits.Cash.Proof.both ℝ q13 q88 q147 q78 q239 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q264 q265 q83
   have q267 := @RankCircuits.Cash.Proof.both ℝ q13 q208 q149 q251 (RankCircuits.Cash.Proof.node q78 q239) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q263 q266 q83
   have q269 := fun (q1 : ¬q11 ≤ q12) => have q93 := (@RankCircuits.Cash.Proof.sendGap ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) q12 q11 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q94 := (@RankCircuits.Cash.Proof.certify ℝ q13 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (Nat.cast q12) RankCircuits.Cash.Proof.eps) (Nat.cast q11) (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.node q87 q88) q66) q92 q93 :); have q133 := (@RankCircuits.Cash.Proof.hadd _ q13 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q94 q124 q132 :);
     have q156 := (@RankCircuits.Cash.Proof.hadd _ q13 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q133 q145 q155 :);
     have q212 := (@RankCircuits.Cash.Proof.hadd _ q13 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q156 q205 q211 :);
     have q268 := (@RankCircuits.Cash.Proof.hadd _ q13 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q212 q260 q267 :); (@RankCircuits.Cash.Proof.hfalse _ q13 q268 :)
   exact Classical.byContradiction q269)

theorem route_card {b i j k} (p : r.Route s.first b i j k)
    (hi : i ≤ s.units) (hj : j ≤ s.units) :
    b.card ≤ P.s.T^30 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.T P.s
   let q3 := q2 ^ 30
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (Multiset.card b))
   have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   let q7 : ℝ := Nat.cast q2
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
   have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
   have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q10
   have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
   have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
   have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 1 q6) rfl
   have q15 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q14
   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 7 7 q6) rfl
   have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 14 1 q6) rfl
   have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q18
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 15 15 q6) rfl
   have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
   have q22 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 30) q21
   have q23 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q22 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q25 := RankCircuits.Cash.Proof.pre q7 30 RankCircuits.Cash.Proof.eps
   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q24 q26 q27
   have q29 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q3) RankCircuits.Cash.Proof.eps) _ _ q23 q28
   have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 q29 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q32 := Multiset.card (first s)
   have q33 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q32)
   have q34 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 ((i + j) * stride P) (q2 ^ 2 :)
   have q35 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 (i + j) (stride P)
   have q36 := @RankCircuits.Cash.Rules.castNatMul ℝ q4 (q2 ^ 12 :) P.s.l
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q6) rfl
   have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q37
   have q39 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 12) q38
   let q40 : ℝ := Nat.cast P.s.l
   have q41 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre q7 12 RankCircuits.Cash.Proof.eps)
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q40 _ _ _ 1 q41) rfl
   have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q40) q42
   have q44 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)
   have q45 := RankCircuits.Cash.Proof.preR q40 _ _ _ 1 (RankCircuits.Cash.Proof.preR q7 _ _ _ 12 q44)
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
   have q47 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast j) 1 RankCircuits.Cash.Proof.eps)
   have q48 := RankCircuits.Cash.Proof.preR q40 _ _ _ 1 (RankCircuits.Cash.Proof.preR q7 _ _ _ 12 q47)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
   have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q49 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatAdd ℝ _ i j) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (Eq.trans q36 q43) q50
   have q52 := RankCircuits.Cash.Proof.preL q40 _ _ _ 1 (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 2 q44)
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
   have q54 := RankCircuits.Cash.Proof.preL q40 _ _ _ 1 (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 2 q47)
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 (@Eq.refl Bool true)
   let q56 := RankCircuits.Cash.Proof.pre q40 1 (RankCircuits.Cash.Proof.pre q7 14 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps))
   let q57 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   let q58 := RankCircuits.Cash.Proof.pre q40 1 (RankCircuits.Cash.Proof.pre q7 14 (RankCircuits.Cash.Proof.pre (Nat.cast j) 1 RankCircuits.Cash.Proof.eps))
   let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q55 (@RankCircuits.Cash.Proof.aj ℝ q4 q57 q59)
   have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q35 q51) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatPow ℝ _ q2 _) q9) q60
   have q62 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q33 (Eq.trans q34 q61) (@RankCircuits.Cash.Proof.right1 ℝ _ q57 q59 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q59) (@RankCircuits.Cash.Proof.aj ℝ _ q57 _))
   have q63 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ _ _ _) q62
   have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card b)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q65 : ℝ := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card b)) 1 RankCircuits.Cash.Proof.eps)
   let q66 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q32) 1 RankCircuits.Cash.Proof.eps
   let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   let q68 := RankCircuits.Cash.Proof.node q67 q59
   have q69 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q57 q65) q68
   have q70 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q57 q65) q69
   have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q63 (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q64) q70
   have q72 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card b) (q32 + (i + j) * stride P * q2 ^ 2 :) (Route.card p)
   have q73 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q57
   let q74 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q57
   let q75 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   have q76 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q73 (@RankCircuits.Cash.Proof.aj ℝ q4 q74 q75)
   let q77 := RankCircuits.Cash.Proof.node q74 q75
   have q78 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q76 q64 (@RankCircuits.Cash.Proof.azr ℝ q4 q77)
   have q79 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.aj ℝ q4 q77 q68)
   let q81 := s.units
   have q82 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge i q81 hi
   have q83 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q81)
   have q84 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast i)
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q83 (RankCircuits.Cash.Proof.normNeg _ _ _ q84 q85) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q87 : ℝ := Nat.cast P.s.G
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q87 _ _ _ 2 2 q6) rfl
   have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q87 _ _ _ 1 1 q6) rfl
   have q90 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q87 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q87)) q89
   have q91 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q90 q88
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q87 _ _ _ 4 4 q6) rfl
   have q93 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q91 q92
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q87 _ _ _ 8 1 q6) rfl
   have q95 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q93 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q87) q94
   have q96 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 P.s.G 9) q95
   have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast q81) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q87 9 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (Nat.cast q81) 1 RankCircuits.Cash.Proof.eps))
   have q99 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q96 (RankCircuits.Cash.Proof.normNeg _ _ _ q83 q97) q98
   have q100 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q81 (P.s.G ^ 9 :) (@few P B r s)
   have q101 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q86 q82) (RankCircuits.Cash.Proof.certify _ _ _ _ q99 q100) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q97 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q102 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q103 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q102
   have q104 := Grains.Proof.lower _ _ _ q103 (@Grains.Proof.head _ q40 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q105 := Grains.Proof.lower _ _ _ q104 (@Grains.Proof.head q40 _ 32 _ (@Grains.Proof.tail _ q40 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q106 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q40 _ 32 _ (@Grains.Proof.tail _ q40 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q107 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q40 _ 32 _ (@Grains.Proof.tail _ q40 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q108 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q105 q106) (Grains.Proof.head _ _ _ _ q107)
   have q109 := Grains.Proof.lower _ _ _ q108 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q87 _ 64 _ q107))
   have q110 := Grains.Proof.pre_pos _ 14 _ q109 Grains.Proof.eps_pos
   have q111 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q104 q110) rfl
   let q112 := RankCircuits.Cash.Proof.pre q7 14 RankCircuits.Cash.Proof.eps
   have q113 := RankCircuits.Cash.Proof.preL q87 _ _ _ 9 (@RankCircuits.Cash.Proof.epsL ℝ q4 q112)
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q40 _ _ _ 1 q113) (@Eq.refl Bool true)
   have q115 := RankCircuits.Cash.Proof.preR q40 _ _ _ 1 (RankCircuits.Cash.Proof.preR q7 _ _ _ 14 q44)
   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q115 (@Eq.refl Bool true)
   let q117 := RankCircuits.Cash.Proof.pre q87 9 q112
   let q118 := RankCircuits.Cash.Proof.pre q40 1 q117
   let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118
   have q120 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56) q119
   have q121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q116 q114 q120
   have q122 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q101 q111 q121
   have q123 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q75
   have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q126 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q57 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q124 q125
   have q127 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q126 q123
   let q128 := RankCircuits.Cash.Proof.node q67 q119
   have q129 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q67 q119) (@RankCircuits.Cash.Proof.aj ℝ q4 q128 q59)
   let q130 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q75
   have q131 := @RankCircuits.Cash.Proof.aj ℝ q4 q130 (RankCircuits.Cash.Proof.node q128 q59)
   have q132 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q127 q129 q131
   have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q6) rfl
   have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q6) rfl
   have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q135
   have q137 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q136 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q7) q134
   have q138 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q2 25) q137
   have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q32) q67 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66) q33 q139
   let q141 := RankCircuits.Cash.Proof.pre q7 25 RankCircuits.Cash.Proof.eps
   let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q141
   have q143 := @RankCircuits.Cash.Proof.aj ℝ q4 q142 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
   have q144 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q138 q140 q143
   have q145 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q32 (q2 ^ 25 :) (@card P B r s)
   have q146 := RankCircuits.Cash.Proof.certify _ _ _ _ q144 q145
   have q147 := @RankCircuits.Cash.Proof.left0 ℝ _ q67 q119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66) RankCircuits.Cash.Proof.z q119 q139 (@RankCircuits.Cash.Proof.azl ℝ q4 q119)
   have q148 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q147 (@RankCircuits.Cash.Proof.aj ℝ q4 q119 q59)
   let q149 := RankCircuits.Cash.Proof.node q130 q142
   have q150 := @RankCircuits.Cash.Proof.aj ℝ q4 q149 (RankCircuits.Cash.Proof.node q119 q59)
   have q151 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q130 q142) q148 q150
   have q153 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge j q81 hj
   have q154 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast j)
   have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast j) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q156 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q83 (RankCircuits.Cash.Proof.normNeg _ _ _ q154 q155) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q157 := RankCircuits.Cash.Proof.certify _ _ _ _ q156 q153
   have q158 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q157 (RankCircuits.Cash.Proof.certify _ _ _ _ q99 q100) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q159 := RankCircuits.Cash.Proof.preR q40 _ _ _ 1 (RankCircuits.Cash.Proof.preR q7 _ _ _ 14 q47)
   have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q159 (@Eq.refl Bool true)
   have q161 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58) q119
   have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q114 q161
   have q163 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q158 q111 q162
   have q164 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q118 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q166 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q118
   have q167 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q164 q165 (@RankCircuits.Cash.Proof.azr ℝ q4 q166)
   have q168 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q167 (@RankCircuits.Cash.Proof.aj ℝ q4 q149 q166)
   have q170 := Grains.Proof.step _ _ _ q108 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q87 _ 64 _ q107)) 25 30 _ 5 _ _ (Grains.Proof.nil q7) rfl
   have q171 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q105 q106) (Grains.Proof.head _ _ _ _ q107) 0 0 _ 5000000 q141 q25 q170 rfl
   have q172 := Grains.Proof.step _ _ _ q105 q106 0 0 _ 320000000 q141 q25 q171 rfl
   have q173 := Grains.Proof.step _ _ _ q104 (@Grains.Proof.head q40 _ 32 _ (@Grains.Proof.tail _ q40 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 10240000000 q141 q25 q172 rfl
   have q174 := Grains.Proof.step _ _ _ q103 (@Grains.Proof.head _ q40 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 327680000000 q141 q25 q173 rfl
   have q175 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q102 0 0 _ 327680000000 q141 q25 q174 rfl
   let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   have q177 := Grains.Proof.repay 1000000 327680000000 13 q141 q25 (RankCircuits.Cash.Proof.node q176 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q141))
     (Grains.Proof.b_one 1000000 rfl) q175 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q178 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q25) rfl
   have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q141) rfl
   let q181 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q141
   have q182 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q25) q181
   have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q179 q180 q182
   have q184 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q177 q178 q183
   have q185 := Grains.Proof.step _ _ _ q108 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail q87 _ 64 _ q107)) 14 30 _ 16 _ _ (Grains.Proof.nil q7) rfl
   have q186 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q105 q106) (Grains.Proof.head _ _ _ _ q107) 0 0 _ 16000000 q112 q25 q185 rfl
   have q187 := Grains.Proof.step _ _ _ q105 q106 9 0 _ 1023999991 q112 q25 q186 rfl
   have q188 := Grains.Proof.step _ _ _ q104 (@Grains.Proof.head q40 _ 32 _ (@Grains.Proof.tail _ q40 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32767999712 q117 q25 q187 rfl
   have q189 := Grains.Proof.step _ _ _ q103 (@Grains.Proof.head _ q40 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 1 0 _ 1048575990783 q117 q25 q188 rfl
   have q190 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q102 0 0 _ 1048575990783 q118 q25 q189 rfl
   have q191 := Grains.Proof.repay 1000000 1048575990783 13 q118 q25 (RankCircuits.Cash.Proof.node q176 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q118))
     (Grains.Proof.b_one 1000000 rfl) q190 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q176)
   have q192 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q25) rfl
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q118) rfl
   let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q118
   have q196 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q25) q195
   have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q194 q196
   have q198 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q191 q192 q197
   have q199 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q25 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q200 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q25
   have q201 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q199 (@RankCircuits.Cash.Proof.aj ℝ q4 q200 q181)
   have q202 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q200 q181) q195
   have q203 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q201 q202
   have q204 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q184 q198 q203
   have q205 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q206 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q204 q205 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q195 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q200 q181 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q200 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q181)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q195))
   have q207 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q176
   have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q25 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q209 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q208 q207
   let q210 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q176
   have q211 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q209 (@RankCircuits.Cash.Proof.aj ℝ q4 q210 q181)
   have q212 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q210 q181) q195
   have q213 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q211 q212
   have q214 := Grains.Proof.pre_pos _ 30 _ q109 Grains.Proof.eps_pos
   have q215 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q214 rfl
   have q216 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q206 q215 q213
   have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q217 q218 q27
   have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q221 := @RankCircuits.Cash.Proof.both ℝ _ q130 q142 q210 q181 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q219 q220 q27
   have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q118 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q223 := @RankCircuits.Cash.Proof.both ℝ _ q149 q166 (RankCircuits.Cash.Proof.node q210 q181) q195 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q221 q222 q27
   have q225 := fun (q1 : ¬Multiset.card b ≤ q3) => have q31 := (@RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) q3 (Multiset.card b) rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q80 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q30 q31) (RankCircuits.Cash.Proof.certify _ _ _ _ q71 q72) q79 :);
     have q133 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q122 q132 :); have q152 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q133 q146 q151 :);
     have q169 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q152 q163 q168 :);
     have q224 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q169 q216 q223 :); (RankCircuits.Cash.Proof.hfalse q224 :)
   exact Classical.byContradiction q225)

theorem seed_vol : volume (r.seed false + r.seed true) ≤ s.tank / (P.s.G : ℝ)^8 := by
  rw [seed,seed,← smul_add,map_nsmul,nsmul_eq_mul]
  unfold tank mass stride
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.T P.s ^ 12 * P.s.l
   let q3 := DFunLike.coe volume (unload r false + unload r true)
   let q4 := Basket.bulk r.toBasket
   let q5 : ℝ := Nat.cast P.s.G
   let q6 := q5 ^ 8
   let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q8 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q9
   let q11 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q10 q12
   have q14 := @RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.ge _ _ _ q13 (@unloads P B r)
   have q15 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q15
   have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q20 := Grains.Proof.pre_pos _ 8 _ (Grains.Proof.lower _ _ _ q18 q19) Grains.Proof.eps_pos
   have q21 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@bulk_nn P B r)
   let q22 : ℝ := Nat.cast s.units
   have q23 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q23) rfl
   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q24
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q23) rfl
   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q23) rfl
   have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
   have q30 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q7 P.s.G 8) q29
   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q22) (RankCircuits.Cash.Proof.normNeg _ _ _ q30 q31) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q33 := @RankCircuits.Cash.Proof.sendCmp ℝ q7 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (P.s.G ^ 8 :) s.units (@large P B r s)
   have q34 := RankCircuits.Cash.Proof.preR q5 _ _ _ 8 (@RankCircuits.Cash.Proof.epsR ℝ q7 q11)
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
   have q36 := RankCircuits.Cash.Proof.preR q22 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q11)
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 q11)
   let q39 := RankCircuits.Cash.Proof.pre q22 1 q11
   have q40 := @RankCircuits.Cash.Proof.aj ℝ q7 q38 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
   have q41 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q35 q37 q40
   have q42 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q21 (RankCircuits.Cash.Proof.certify _ _ _ _ q32 q33) q41
   have q43 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q44 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q43)
   have q45 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q43))
   have q46 := Grains.Proof.pre_pos _ 12 _ q45 Grains.Proof.eps_pos
   have q47 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ q17 q46) rfl
   have q48 := @RankCircuits.Cash.Rules.castNatMul ℝ q7 (Scale.T P.s ^ 12 :) P.s.l
   have q49 := @RankCircuits.Cash.Rules.castNatPow ℝ q7 (Scale.T P.s) 12
   let q50 : ℝ := Nat.cast (Scale.T P.s)
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q50 _ _ _ 2 1 q23) rfl
   have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q23) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q50) q51
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q50 _ _ _ 3 3 q23) rfl
   have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q53
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q50 _ _ _ 6 6 q23) rfl
   have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
   let q57 : ℝ := Nat.cast P.s.l
   have q58 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre q50 12 RankCircuits.Cash.Proof.eps)
   have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q57 _ _ _ 1 q58) rfl
   have q60 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q49 q56) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q57) q59
   have q61 := @RankCircuits.Cash.Proof.preL ℝ _ q50 RankCircuits.Cash.Proof.eps q8 q8 12 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
   let q62 := RankCircuits.Cash.Proof.pre q50 12 q8
   have q63 := @RankCircuits.Cash.Proof.preL ℝ _ q57 (RankCircuits.Cash.Proof.pre q50 12 RankCircuits.Cash.Proof.eps) q8 q62 1 q61
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
   have q65 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q48 q60) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q64
   have q66 := @RankCircuits.Cash.Rules.castNatMul ℝ q7 s.units q2
   have q67 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre q22 1 RankCircuits.Cash.Proof.eps)
   have q68 := RankCircuits.Cash.Proof.preR q57 _ _ _ 1 (RankCircuits.Cash.Proof.preR q50 _ _ _ 12 q67)
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 (@Eq.refl Bool true)
   have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q22) (@Eq.trans ℝ _ _ _ q48 q60) q69
   have q71 := RankCircuits.Cash.Proof.preL q22 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q11)
   have q72 := @RankCircuits.Cash.Proof.preL ℝ _ q57 (RankCircuits.Cash.Proof.pre q50 12 (RankCircuits.Cash.Proof.pre q22 1 RankCircuits.Cash.Proof.eps)) q11 (RankCircuits.Cash.Proof.pre q50 12 q39) 1
     (RankCircuits.Cash.Proof.preL q50 _ _ _ 12 q71)
   have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
   have q74 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q66 q70) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q73
   let q75 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q76 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q75)
   have q77 := RankCircuits.Cash.Proof.preL q50 _ _ _ 12 (RankCircuits.Cash.Proof.preL q22 _ _ _ 1 q76)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q57 _ _ _ 1 q77) rfl
   have q79 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q78
   have q80 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ q6) q79
   let q81 := RankCircuits.Cash.Proof.pre q50 12 (RankCircuits.Cash.Proof.pre q22 1 (RankCircuits.Cash.Proof.pre q4 1 q75))
   have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre q57 1 q81) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q65 (RankCircuits.Cash.Proof.normNeg _ _ _ q80 q82) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q85 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q62 RankCircuits.Cash.Proof.eps q62 8 (@RankCircuits.Cash.Proof.epsR ℝ q7 q62)
   have q86 := @RankCircuits.Cash.Proof.preL ℝ _ q57 q62 (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q5 8 q62) 1 q85
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 (@Eq.refl Bool true)
   have q88 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q81 RankCircuits.Cash.Proof.eps q81 8 (@RankCircuits.Cash.Proof.epsR ℝ q7 q81)
   have q89 := @RankCircuits.Cash.Proof.preL ℝ _ q57 q81 (RankCircuits.Cash.Proof.pre q5 8 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q5 8 q81) 1 q88
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q89 (@Eq.refl Bool true)
   have q91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q90 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q93 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q75 RankCircuits.Cash.Proof.eps q75 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q75)
   have q94 := @RankCircuits.Cash.Proof.preR ℝ _ q22 q75 q11 (RankCircuits.Cash.Proof.pre q4 1 q75) 1 q93
   have q95 := RankCircuits.Cash.Proof.preL q5 _ _ _ 8 (RankCircuits.Cash.Proof.preR q50 _ _ _ 12 q94)
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q57 _ _ _ 1 q95) rfl
   let q97 := RankCircuits.Cash.Proof.pre q57 1 (RankCircuits.Cash.Proof.pre q50 12 q39)
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q97) (@Eq.refl Bool true)
   let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   have q100 := @RankCircuits.Cash.Proof.aj ℝ q7 q99 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q57 1 (RankCircuits.Cash.Proof.pre q5 8 q81)))
   have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q96 q100
   have q102 := RankCircuits.Cash.Proof.preL q5 _ _ _ 8 (@RankCircuits.Cash.Proof.epsL ℝ q7 q75)
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
   have q104 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 q75)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q105 := Grains.Proof.invert _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q7 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q103 q104
   have q107 := @RankCircuits.Cash.Proof.preL ℝ _ q50 RankCircuits.Cash.Proof.eps q39 q39 12 (@RankCircuits.Cash.Proof.epsL ℝ q7 q39)
   have q108 := @RankCircuits.Cash.Proof.preL ℝ _ q57 (RankCircuits.Cash.Proof.pre q50 12 RankCircuits.Cash.Proof.eps) q39 (RankCircuits.Cash.Proof.pre q50 12 q39) 1 q107
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q108 (@Eq.refl Bool true)
   have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q57 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q5 _ q8 q62 8 q61)) rfl
   have q111 := @RankCircuits.Cash.Proof.aj ℝ q7 q99 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q57 1 (RankCircuits.Cash.Proof.pre q5 8 q62)))
   have q112 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q109 q110 q111
   have q115 := RankCircuits.Cash.Proof.preL q5 _ _ _ 8 (@RankCircuits.Cash.Proof.epsL ℝ q7 q11)
   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q115 rfl
   have q117 := RankCircuits.Cash.Proof.preL q5 _ _ _ 8 (@RankCircuits.Cash.Proof.epsL ℝ q7 q8)
   have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   have q119 := @RankCircuits.Cash.Proof.aj ℝ q7 q38 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 8 q8))
   have q120 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q116 q118 q119
   have q123 := fun (q1 : ¬Nat.cast q2 * q3 ≤ Nat.cast (s.units * q2) * q4 / q6) => have q84 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q83 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q92 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q84 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q91 :); have q106 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q92
     (RankCircuits.Cash.Proof.heqMul _ _ _ q105 q101) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q99 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q99) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q113 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q106 q112 :); have q114 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q42 q113
     (@RankCircuits.Cash.Proof.left1 ℝ _ q38 _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ q38 _)) :); have q121 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q114 q120 :); have q122 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q14 q121
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     (RankCircuits.Cash.Proof.hfalse q122 :)
   exact Classical.byContradiction q123)

theorem vol : volume s.first ≤ 2 * s.tank := by
  have f := volume_mono s.fuel
  have t : volume (s.mass • r.demand) ≤ s.tank := by
    rw [map_nsmul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left r.demand_vol (Nat.cast_nonneg _)
  rw [first,start,map_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe volume (seed r false + seed r true)
   let q3 := DFunLike.coe volume (s.units • injection r)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := tank s
   have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
   have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11)
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11))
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
   have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q27) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (@tank_ge P B r s)
   let q30 : ℝ := Nat.cast P.s.G
   have q31 := Grains.Proof.step _ _ _ q9 q10 0 8 _ 8 _ _ (Grains.Proof.nil q30) rfl
   let q32 := RankCircuits.Cash.Proof.pre q30 8 RankCircuits.Cash.Proof.eps
   have q33 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 256 RankCircuits.Cash.Proof.eps q32 q31 rfl
   have q34 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 8192 RankCircuits.Cash.Proof.eps q32 q33 rfl
   have q35 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 8192 RankCircuits.Cash.Proof.eps q32 q34 rfl
   let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q37 := Grains.Proof.repay 1000000 8192 13 RankCircuits.Cash.Proof.eps q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q36) (Grains.Proof.b_one 1000000 rfl) q35 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q38 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) q16 rfl
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q15 q32) rfl
   have q41 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32)
   have q42 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q41
   have q43 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q37 q38 q42
   have q44 := Grains.Proof.pre_pos _ 8 _ (Grains.Proof.lower _ _ _ q9 q10) Grains.Proof.eps_pos
   have q45 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q44 rfl
   have q46 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q36
   have q47 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q32 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q48 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q43 q45 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q47 q46)
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q26) rfl
   have q50 := RankCircuits.Cash.Proof.preR q30 _ _ _ 8 (@RankCircuits.Cash.Proof.epsR ℝ q15 q26)
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q50 rfl
   have q52 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q30 8 q26))
   have q53 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q49 q51 q52
   let q54 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q54) rfl
   have q56 := RankCircuits.Cash.Proof.preR q30 _ _ _ 8 (@RankCircuits.Cash.Proof.epsR ℝ q15 q54)
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   let q58 := RankCircuits.Cash.Proof.pre q30 8 q54
   let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   have q60 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54) q59
   have q61 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q55 q57 q60
   have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q61 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q63 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 q48 q62
   have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q54 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q65 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q5 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ _ 2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ q54 q54 _ _ _
     (@RankCircuits.Cash.Proof.epsL ℝ _ q54) rfl)) q64
   let q66 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   let q68 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   have q70 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) (@RankCircuits.Cash.Proof.ajs ℝ q15 q67 q69)
   have q71 := @RankCircuits.Cash.Proof.ajs ℝ q15 q69 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q54)
   have q72 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q54) q69) q67
   have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 q65 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q71 q72)
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q56 rfl
   have q76 := @RankCircuits.Cash.Proof.preR ℝ _ q30 q68 RankCircuits.Cash.Proof.eps q68 8 (@RankCircuits.Cash.Proof.epsR ℝ q15 q68)
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 (@Eq.refl Bool true)
   let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q58
   let q79 := RankCircuits.Cash.Proof.pre q30 8 q68
   let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   have q81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q77 (@RankCircuits.Cash.Proof.aj ℝ q15 q78 q80)
   have q82 := @RankCircuits.Cash.Proof.preR ℝ _ q30 q66 RankCircuits.Cash.Proof.eps q66 8 (@RankCircuits.Cash.Proof.epsR ℝ q15 q66)
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 (@Eq.refl Bool true)
   let q84 := RankCircuits.Cash.Proof.pre q30 8 q66
   have q85 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q78 q80) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84)
   have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q83 q85
   let q88 := q30 ^ 8
   let q89 := RankCircuits.Cash.Proof.pre q88⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q90 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q89)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 (@Eq.refl Bool true)
   have q92 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q88⁻¹)) q91
   have q93 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q5 q88) q92
   have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q67 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q94
   let q96 := RankCircuits.Cash.Proof.pre q5 1 q89
   have q97 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
   have q98 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q93 q95 q97
   have q99 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q98 (@seed_vol P B r s)
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q82 rfl
   have q101 := @RankCircuits.Cash.Proof.preR ℝ _ q30 q96 RankCircuits.Cash.Proof.eps q96 8 (@RankCircuits.Cash.Proof.epsR ℝ q15 q96)
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 (@Eq.refl Bool true)
   have q103 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q30 8 q96)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84)
   have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q102 q100 q103
   have q105 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q99 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q104
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q30 _ _ _ 2 2 q16) rfl
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q30 _ _ _ 1 1 q16) rfl
   have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q30 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q30)) q107
   have q109 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q108 q106
   have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q30 _ _ _ 4 4 q16) rfl
   have q111 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q109 q110
   have q112 := RankCircuits.Cash.Proof.preL q30 _ _ _ 8 (@RankCircuits.Cash.Proof.epsL ℝ q15 q89)
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
   have q114 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q30 8 q89)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q115 := Grains.Proof.invert _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q88⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q113 q114
   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q54) rfl
   have q117 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q89 RankCircuits.Cash.Proof.eps q89 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q89)
   have q118 := @RankCircuits.Cash.Proof.preL ℝ _ q30 q89 q54 q96 8 q117
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q118 (@Eq.refl Bool true)
   have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q116 q119 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q121 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q105 (RankCircuits.Cash.Proof.heqMul _ _ _ q115 q120) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q123 := DFunLike.coe volume (mass s • demand r)
   have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q124
   let q126 := RankCircuits.Cash.Proof.pre q123 1 RankCircuits.Cash.Proof.eps
   have q127 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
   have q128 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q123) q125 q127
   have q129 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q128 f
   have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q76 rfl
   have q131 := @RankCircuits.Cash.Proof.preR ℝ _ q30 q126 RankCircuits.Cash.Proof.eps q126 8 (@RankCircuits.Cash.Proof.epsR ℝ q15 q126)
   have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 (@Eq.refl Bool true)
   let q133 := RankCircuits.Cash.Proof.pre q30 8 q126
   have q134 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q79) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q133)
   have q135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q132 q134
   have q136 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q129 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q135
   have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @RankCircuits.Cash.Proof.normNeg ℝ _ q123 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q123) q138
   let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
   have q141 := @RankCircuits.Cash.Proof.aj ℝ q15 q140 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126)
   have q142 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) q139 q141
   have q143 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q142 t
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q131 rfl
   have q145 := @RankCircuits.Cash.Proof.aj ℝ q15 q59 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q133)
   have q146 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q144 q145
   have q147 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q143 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q146
   have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q149 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q58 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q150 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q151 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q149 (@RankCircuits.Cash.Proof.aj ℝ q15 q140 q150)
   have q152 := @RankCircuits.Cash.Proof.azr ℝ q15 (RankCircuits.Cash.Proof.node q140 q150)
   have q153 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q151 q148 q152
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q26) rfl
   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q50 rfl
   have q158 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q156 q157 q52
   have q161 := fun (q1 : ¬q2 + q3 ≤ 2 * q5) => have q74 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q73 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q87 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q74
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q44 rfl) q86 :); have q122 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q87 q121 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q78 q80 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q78 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q80)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q84 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q137 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q122 q136 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q80 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q79 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q154 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q137 q147 q153 :);
     have q155 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q154 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q59 q140 q150 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q159 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q155 q158 :); have q160 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q159 q48
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q36 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     (RankCircuits.Cash.Proof.hfalse q160 :)
   exact Classical.byContradiction q161)

/-- Initial stock respects the debt budget with a little extra for seeds. -/
theorem budget :
    dot P.credit s.first ≤ s.mass * r.burden + s.tank / (P.s.G : ℝ)^5 := by
  have e : dot P.credit (s.units • r.injection) = s.mass * r.burden := by
    rw [mass,stride,injection,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,r.deficit_price]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.T P.s ^ 12
     let q3 : ℝ := Nat.cast P.s.l
     let q4 := Nat.cast s.units * (Nat.cast q2 * (q3 * burden r))
     let q5 := Nat.cast (s.units * (q2 * P.s.l)) * burden r
     let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q8 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast s.units)
     have q9 := @RankCircuits.Cash.Rules.castNatMul ℝ q7 q2 P.s.l
     have q10 := @RankCircuits.Cash.Rules.castNatPow ℝ q7 (Scale.T P.s) 12
     have q11 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
     let q12 : ℝ := Nat.cast (Scale.T P.s)
     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 1 1 q11) rfl
     have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q13
     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 2 1 q11) rfl
     have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q12) q15
     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 3 3 q11) rfl
     have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q12 _ _ _ 6 6 q11) rfl
     have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
     have q21 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre q12 12 RankCircuits.Cash.Proof.eps)
     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q21) rfl
     have q23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q10 q20) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q22
     have q24 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (Nat.cast s.units) 1 RankCircuits.Cash.Proof.eps)
     have q25 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (RankCircuits.Cash.Proof.preR q12 _ _ _ 12 q24)
     have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
     have q27 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q8 (Eq.trans q9 q23) q26
     have q28 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ _ _ _) q27
     have q29 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (burden r)
     have q30 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (burden r) 1 RankCircuits.Cash.Proof.eps)
     have q31 := RankCircuits.Cash.Proof.preL (Nat.cast s.units) _ _ _ 1 q30
     have q32 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (RankCircuits.Cash.Proof.preL q12 _ _ _ 12 q31)
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q28 q29 q33
     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q30) rfl
     have q36 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q29 q35
     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q12 _ _ _ 12 q30)) rfl
     have q38 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q10 q20) q36 q37
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ q12 _ _ _ 12 q31)) rfl
     have q40 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q8 q38 q39
     have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q12 12 (RankCircuits.Cash.Proof.pre (Nat.cast s.units) 1 (RankCircuits.Cash.Proof.pre
       (burden r) 1 RankCircuits.Cash.Proof.eps)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q41) q41
     have q43 := fun (q6 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q4 q5) => RankCircuits.Cash.Proof.certify _ _ _ _ q42 q6
     have q46 := fun (q44 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt q5 q4) => RankCircuits.Cash.Proof.certify _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 q5 _ _ _ q40
       (@RankCircuits.Cash.Proof.normNeg ℝ _ q5 _ _ q34 q41) q41) q44
     have q49 := fun (q48 : RankCircuits.Cash.Proof.Holds (K := ℝ) RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.z) => RankCircuits.Cash.Proof.hfalse q48
     have q50 := fun (q1 : ¬q4 = q5) => have q47 := (Or.imp q43 q46 (RankCircuits.Cash.Proof.neCases _ _ _ q1) :); (Or.elim q47 q49 q49 :)
     exact Classical.byContradiction q50)
  rw [first,start,map_add,e]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := seed r false + seed r true
   let q3 := DFunLike.coe (dot (credit P)) q2
   let q4 : ℝ := Nat.cast (mass s)
   let q5 := tank s
   let q6 : ℝ := Nat.cast P.s.G
   let q7 := q6 ^ 5
   let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (burden r)
   have q10 := @RankCircuits.Cash.Proof.epsL ℝ q8 (RankCircuits.Cash.Proof.pre (burden r) 1 RankCircuits.Cash.Proof.eps)
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q10) rfl
   have q12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q9 q11
   let q13 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre (burden r) 1 RankCircuits.Cash.Proof.eps)
   have q15 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
   have q16 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q12 q15
   let q17 := RankCircuits.Cash.Proof.pre q7⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q18 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q17)
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 (@Eq.refl Bool true)
   have q20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q7⁻¹)) q19
   have q21 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 q5 q7) q20
   have q22 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 q21 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
   let q25 := RankCircuits.Cash.Proof.pre q5 1 q17
   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q23 q24
   have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q27) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q23
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q30 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q31 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q30
   have q32 := Grains.Proof.lower _ _ _ q31 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q33 := Grains.Proof.lower _ _ _ q32 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q34 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q35 := Grains.Proof.pre_pos _ 5 _ (Grains.Proof.lower _ _ _ q33 q34) Grains.Proof.eps_pos
   have q36 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q13 RankCircuits.Cash.Proof.eps q13 5 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
   have q38 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q25 RankCircuits.Cash.Proof.eps q25 5 (@RankCircuits.Cash.Proof.epsR ℝ q8 q25)
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 (@Eq.refl Bool true)
   have q40 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 5 q13)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 5 q25))
   have q41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q37 q39 q40
   have q43 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q43) rfl
   have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6)) q44
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q43) rfl
   have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q46
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q43) rfl
   have q49 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q48
   have q50 := RankCircuits.Cash.Proof.preL q6 _ _ _ 5 (@RankCircuits.Cash.Proof.epsL ℝ q8 q17)
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q52 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 5 q17)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q53 := Grains.Proof.invert _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q7⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q35 rfl) q51 q52
   let q54 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q54) rfl
   have q56 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q17 RankCircuits.Cash.Proof.eps q17 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q17)
   have q57 := @RankCircuits.Cash.Proof.preL ℝ _ q6 q17 q54 q25 5 q56
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
   have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q58 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q61 := Grains.Proof.pre_pos _ 3 _ (Grains.Proof.lower _ _ _ q33 q34) Grains.Proof.eps_pos
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q43) rfl
   have q63 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q6) q62
   let q64 := DFunLike.coe volume q2
   let q65 := RankCircuits.Cash.Proof.pre q64 1 RankCircuits.Cash.Proof.eps
   have q66 := RankCircuits.Cash.Proof.preL q6 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q8 q65)
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 (@Eq.refl Bool true)
   have q68 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q64) q67
   have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q3) q69
   have q71 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 3 q65)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q68 q70 q71
   have q73 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 (@dot_credit P q2)
   have q74 := Grains.Proof.pre_pos _ 8 _ (Grains.Proof.lower _ _ _ q33 q34) Grains.Proof.eps_pos
   have q75 := RankCircuits.Cash.Proof.preR q6 _ _ _ 8 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
   have q77 := @RankCircuits.Cash.Proof.preB ℝ _ q6 q65 RankCircuits.Cash.Proof.eps q65 3 8 (@RankCircuits.Cash.Proof.epsR ℝ q8 q65)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
   let q79 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 8 q13)
   let q80 := RankCircuits.Cash.Proof.pre q6 11 q65
   have q81 := @RankCircuits.Cash.Proof.aj ℝ q8 q79 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80)
   have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q81
   have q83 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q73 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q74 rfl) q82
   let q84 := q6 ^ 8
   let q85 := RankCircuits.Cash.Proof.pre q84⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q86 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q85)
   have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 (@Eq.refl Bool true)
   have q88 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q84⁻¹)) q87
   have q89 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 q5 q84) q88
   have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := @RankCircuits.Cash.Proof.normNeg ℝ _ q64 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q64) q90
   let q92 := RankCircuits.Cash.Proof.pre q5 1 q85
   have q93 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
   have q94 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q89 q91 q93
   have q95 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q94 (@seed_vol P B r s)
   have q96 := RankCircuits.Cash.Proof.preR q6 _ _ _ 8 (@RankCircuits.Cash.Proof.epsR ℝ q8 q65)
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 rfl
   have q98 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q92 RankCircuits.Cash.Proof.eps q92 8 (@RankCircuits.Cash.Proof.epsR ℝ q8 q92)
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 (@Eq.refl Bool true)
   have q100 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q6 8 q65)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 8 q92))
   have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q99 q100
   have q102 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q95 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q74 rfl) q101
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 4 q43) rfl
   have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q103
   have q105 := RankCircuits.Cash.Proof.preL q6 _ _ _ 8 (@RankCircuits.Cash.Proof.epsL ℝ q8 q85)
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
   have q107 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 8 q85)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q108 := Grains.Proof.invert _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q84⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q74 rfl) q106 q107
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q54) rfl
   have q110 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q85 RankCircuits.Cash.Proof.eps q85 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q85)
   have q111 := @RankCircuits.Cash.Proof.preL ℝ _ q6 q85 q54 q92 8 q110
   have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q111 (@Eq.refl Bool true)
   have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q112 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q102 (RankCircuits.Cash.Proof.heqMul _ _ _ q108 q113) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q115 := RankCircuits.Cash.Proof.preB q6 _ _ _ 8 3 (@RankCircuits.Cash.Proof.epsR ℝ q8 q65)
   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q115 rfl
   have q117 := RankCircuits.Cash.Proof.preR q6 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q8 q54)
   have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 3 q54)
   have q120 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80) q119
   have q121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q116 q118 q120
   have q122 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q114 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q61 rfl) q121
   have q123 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q83 q122 (@RankCircuits.Cash.Proof.left1 ℝ _ q79 _ _ q119 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q119 _ _ q119
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q80 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q119)) (@RankCircuits.Cash.Proof.aj ℝ _ q79 q119))
   have q124 := RankCircuits.Cash.Proof.preL q6 _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ q8 q54)
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
   have q126 := @RankCircuits.Cash.Proof.preB ℝ _ q6 RankCircuits.Cash.Proof.eps q13 q13 3 5 (@RankCircuits.Cash.Proof.epsL ℝ q8 q13)
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 (@Eq.refl Bool true)
   have q128 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q125 q127 (@RankCircuits.Cash.Proof.ajs ℝ q8 q119 q79)
   have q129 := Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.ge _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q61 rfl) q123 q128
   have q131 := fun (q1 : ¬q3 + q4 * burden r ≤ q4 * burden r + q5 / q7) => have q29 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q42 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q35 rfl) q41 :); have q60 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q42
     (RankCircuits.Cash.Proof.heqMul _ _ _ q53 q59) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q130 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q60 q129 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q24) :); (RankCircuits.Cash.Proof.hfalse q130 :)
   exact Classical.byContradiction q131)

end Schedule
end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
