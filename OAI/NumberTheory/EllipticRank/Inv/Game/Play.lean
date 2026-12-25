-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Game.Basket
public import OAI.NumberTheory.EllipticRank.Inv.API.Sums

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

abbrev Heights (P : Palette) := P.C.Tok → ℝ

/-- Height debit (discount outputs if applicable). -/
def Trade.debt (t : P.Trade) (h : P.Heights) :=
  t.input.total h - t.payout * t.output.total h

namespace Book

/-- Basket of controlled length. -/
structure Play (B : P.Book) extends B.Basket where
  many : P.s.T ≤ toBasket.count
  count_le : toBasket.count ≤ 2 * P.s.T

namespace Play
variable {B : P.Book} (r : B.Play)

theorem job_size (f) : (r.job f).size ≤ 2 * P.s.T :=
  (r.count_job f).trans r.count_le

theorem sale_size : r.sale.size ≤ 2 * P.s.T :=
  r.count_sale.trans r.count_le

theorem vol_nn : 0 ≤ r.total Trade.vol :=
  dot_nn (fun t _ => t.val.vol_nn)

theorem vol_le : r.total Trade.vol ≤ r.bulk := by
  unfold Basket.bulk; (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Basket.total r.toBasket Trade.vol
                       let q3 : ℝ := Nat.cast (Basket.count r.toBasket)
                       let q4 : ℝ := Nat.cast P.s.M
                       let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q6 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 (Basket.count r.toBasket)
                       have q7 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q6
                       have q8 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps)
                       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q8) rfl
                       have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) q9
                       have q11 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q3 q4) q10
                       have q12 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q11 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q13 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                       have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q15 q13
                       have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q16) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q14
                         (@RankCircuits.Cash.Proof.azl ℝ _ _))
                       have q19 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q19
                       have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q23 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q24 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q25 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24)
                       have q26 := Grains.Proof.pre_pos _ 1 _ q25 Grains.Proof.eps_pos
                       have q27 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps))
                       have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q4 _ _ _ 1 q27) (@Eq.refl Bool true)
                       have q30 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps)
                       have q31 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q30)
                       have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
                       have q33 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
                       have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 (@Eq.refl Bool true)
                       have q35 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                         (RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps))))
                       have q36 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q34 q32 q35
                       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q8) rfl
                       have q38 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                         ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q39 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q37 q38
                       have q42 := fun (q1 : ¬q2 ≤ q2 + q3 / q4) => have q18 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 (@RankCircuits.Cash.Proof.negLE ℝ _ q2 _ q1) :);
                         have q29 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q18 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q26 rfl) q28 :); have q40 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q29
                         (RankCircuits.Cash.Proof.heqMul _ _ _ q39 q36) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                         have q41 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 q40 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (RankCircuits.Cash.Proof.hfalse q41 :)
                       exact Classical.byContradiction q42)

theorem bulk_low : (P.s.T : ℝ) / P.s.M ≤ r.bulk := by
  unfold Basket.bulk; (set_option backward.isDefEq.respectTransparency false in
                       let q2 : ℝ := Nat.cast (Scale.T P.s)
                       let q3 : ℝ := Nat.cast P.s.M
                       let q4 := Basket.total r.toBasket Trade.vol
                       let q5 : ℝ := Nat.cast (Basket.count r.toBasket)
                       let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                       have q7 := @RankCircuits.Cash.Proof.sendCmp ℝ q6 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Scale.T P.s) (Basket.count r.toBasket) (@many P B r)
                       let q8 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                       have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q9
                       let q11 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                       have q12 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                       have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) q10 q12
                       have q14 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                         (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@vol_nn P B r)
                       have q15 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                       have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q15
                       have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                       have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                       have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q20)
                       have q22 := Grains.Proof.pre_pos _ 1 _ q21 Grains.Proof.eps_pos
                       let q23 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                       have q24 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q23)
                       have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
                       have q26 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q14 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q25
                       let q27 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                       have q28 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q27)
                       have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                       have q30 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q29
                       have q31 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q2 q3) q30
                       have q32 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q27)
                       have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                       have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) q33
                       have q35 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q5 q3) q34
                       have q36 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q35 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                       have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q38 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                       let q39 := RankCircuits.Cash.Proof.pre q5 1 q27
                       have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                       have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q37 q40 q38
                       have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 (RankCircuits.Cash.Proof.normNeg _ _ _ q36 q41) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                       let q44 := RankCircuits.Cash.Proof.pre q2 1 q27
                       have q45 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q44)
                       have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 (@Eq.refl Bool true)
                       have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                       let q48 := RankCircuits.Cash.Proof.pre q3 1 q44
                       let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                       let q50 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q23)
                       have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q47 (@RankCircuits.Cash.Proof.ajs ℝ q6 q49 q50)
                       have q52 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q39 RankCircuits.Cash.Proof.eps q39 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q39)
                       have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 (@Eq.refl Bool true)
                       let q54 := RankCircuits.Cash.Proof.pre q3 1 q39
                       have q55 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q50 q49) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
                       have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q55
                       have q58 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q27)
                       have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q58) (@Eq.refl Bool true)
                       have q60 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q27)
                       have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q3 _ _ _ 1 q60) rfl
                       let q62 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48
                       let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                       have q64 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q59 q61 (@RankCircuits.Cash.Proof.ajs ℝ q6 q62 q63)
                       have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q8) rfl
                       have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q11) (@Eq.refl Bool true)
                       let q67 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                       let q68 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                       have q69 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q65 q66 (@RankCircuits.Cash.Proof.aj ℝ q6 q67 q68)
                       have q70 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q67 q63) (RankCircuits.Cash.Proof.node q68 q62)
                       have q71 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q67 q63) (@RankCircuits.Cash.Proof.aj ℝ q6 q68 q62) q70
                       have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q64 q71
                       have q73 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q27)
                       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                       have q75 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 q27)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                       have q76 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q3⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q74 q75
                       have q80 := fun (q1 : ¬q2 / q3 ≤ q4 + q5 / q3) => have q43 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                         have q57 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q43 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q56 :); have q77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q57
                         (RankCircuits.Cash.Proof.heqMul _ _ _ q76 q72) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ q67 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q67 q63 _ _ q67 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _
                         (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q67)) (@RankCircuits.Cash.Proof.both ℝ _ q50 q49 q68 q62 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q50 q68) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _
                         (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q67 _)) :);
                         have q78 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 q77 (@RankCircuits.Cash.Proof.right1 ℝ _ q67 _ _ q68 _
                         (@RankCircuits.Cash.Proof.right1 ℝ _ q68 q50 _ _ q68 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q68)) (@RankCircuits.Cash.Proof.aj ℝ q6 q67 q68)) :);
                         have q79 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q13 q7) q78 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q67 q68 _ _ _
                         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) q38) :); (RankCircuits.Cash.Proof.hfalse q79 :)
                       exact Classical.byContradiction q80)

theorem bulk_one : 1 ≤ r.bulk := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Basket.bulk r.toBasket)
                                     let q4 : ℝ := Nat.cast (Scale.T P.s)
                                     let q5 : ℝ := Nat.cast P.s.M
                                     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                     have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q6) rfl
                                     have q8 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q5⁻¹)) q7
                                     have q9 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 q4 q5) q8
                                     have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q10) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q12 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (@bulk_low P B r)
                                     have q13 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                     have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q13
                                     have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                     have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                     have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
                                     have q20 := Grains.Proof.pre_pos _ 1 _ q19 Grains.Proof.eps_pos
                                     have q21 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps)
                                     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q21) rfl
                                     have q23 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                     have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q23) (@Eq.refl Bool true)
                                     have q25 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre
                                       (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q4 1
                                       (RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps))))
                                     have q26 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q22 q24 q25
                                     have q27 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q12 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q26
                                     let q28 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q28) rfl
                                     have q30 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                     have q31 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (RankCircuits.Cash.Proof.preR q4 _ _ _ 1 q30)
                                     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
                                     have q33 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q32 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q5 _ _ _ 1 q6) rfl
                                     have q35 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps)))
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q36 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q5) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q34 q35
                                     have q37 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q27 (RankCircuits.Cash.Proof.heqMul _ _ _ q36 q33) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                       (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps))
                                     have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q38) q39
                                     let q42 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q42) rfl
                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q5 _ _ _ 1 q21) rfl
                                     have q45 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 (RankCircuits.Cash.Proof.pre
                                       (Basket.bulk r.toBasket) 1 RankCircuits.Cash.Proof.eps)))
                                     have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q44 q45
                                     have q49 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head q5 q4 1000000 _ (@Grains.Proof.tail _ q5 64 _ q18)) 0 1 _ 1 _ _ (Grains.Proof.nil q4) rfl
                                     have q50 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18) 1 0 _ 999999 RankCircuits.Cash.Proof.eps q28 q49 rfl
                                     have q51 := Grains.Proof.step _ _ _ q16 q17 0 0 _ 63999936 q42 q28 q50 rfl
                                     have q52 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                       (Scale.grain P.s))))) 0 0 _ 2047997952 q42 q28 q51 rfl
                                     have q53 := Grains.Proof.step _ _ _ q14 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535934464 q42 q28 q52 rfl
                                     have q54 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q13 0 0 _ 65535934464 q42 q28 q53 rfl
                                     have q55 := Grains.Proof.repay 1000000 65535934464 13 q42 q28 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q42)) (Grains.Proof.b_one 1000000 rfl) q54 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q56 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q28) rfl
                                     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q42) rfl
                                     have q59 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q28) (RankCircuits.Cash.Proof.leaf
                                       ⟨0, 1, 0⟩ q42)
                                     have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q59
                                     have q61 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q55 q56 q60
                                     have q62 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head q5 q4 1000000 _ (@Grains.Proof.tail _ q5 64 _ q18))
                                     have q63 := Grains.Proof.pre_pos _ 1 _ q62 Grains.Proof.eps_pos
                                     have q64 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q63 rfl
                                     have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q28 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                     have q66 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
                                     have q67 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q61 q64 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q65 q66)
                                     have q69 := fun (q1 : ¬1 ≤ Basket.bulk r.toBasket) => have q41 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                       have q47 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q41 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q46 :);
                                       have q48 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 q47 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                       have q68 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q67 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                       (RankCircuits.Cash.Proof.hfalse q68 :)
                                     exact Classical.byContradiction q69)

theorem bulk_nn : 0 ≤ r.bulk := zero_le_one.trans r.bulk_one

theorem total_bound {f : P.Trade → ℝ} {a : ℝ} (h : ∀ t, f t ≤ a) :
    r.total f ≤ r.count * a :=
  (dot_le (g := fun _ => a) (fun t _ => h t.val)).trans_eq (by rw [dot_const,nsmul_eq_mul]; rfl)

theorem bulk_high : r.bulk ≤ (P.s.T : ℝ)^2 := by
  unfold Basket.bulk
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Basket.total r.toBasket Trade.vol
   let q3 : ℝ := Nat.cast (Basket.count r.toBasket)
   let q4 : ℝ := Nat.cast P.s.M
   let q5 : ℝ := Nat.cast (Scale.T P.s)
   have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
   have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11)
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head q4 q5 1000000 _ (@Grains.Proof.tail _ q4 64 _ q11))
   have q14 := Grains.Proof.pre_pos _ 1 _ q13 Grains.Proof.eps_pos
   let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q16 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q17 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q16)
   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q4⁻¹)) q18
   have q20 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q15 q3 q4) q19
   have q21 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q20 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q22 := @RankCircuits.Cash.Proof.epsL ℝ q15 RankCircuits.Cash.Proof.eps
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q22) rfl
   have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q23
   let q25 := RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps
   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q21 (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q26) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q29 := Grains.Proof.pre_pos _ 1 _ q12 Grains.Proof.eps_pos
   have q30 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q25)
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
   let q32 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q33 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q32)
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
   let q35 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q25)
   let q36 := RankCircuits.Cash.Proof.pre q4 1 q32
   let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q38 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q31 q34 (@RankCircuits.Cash.Proof.ajs ℝ q15 q35 q37)
   let q39 := RankCircuits.Cash.Proof.pre q3 1 q16
   have q40 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q39)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 (@Eq.refl Bool true)
   let q42 := RankCircuits.Cash.Proof.pre q4 1 q39
   have q43 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.node q37 q35) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
   have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q41 q43
   have q46 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q16)
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q46) (@Eq.refl Bool true)
   let q48 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q48) (@Eq.refl Bool true)
   let q50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
   have q51 := @RankCircuits.Cash.Proof.ajs ℝ q15 q50 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
   have q52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q47 q51
   have q53 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q15 q16)
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   have q55 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q16)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q56 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q15 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q54 q55
   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q22) rfl
   have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q4)) q58
   have q60 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q48 RankCircuits.Cash.Proof.eps q48 2 (@RankCircuits.Cash.Proof.epsR ℝ q15 q48)
   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 (@Eq.refl Bool true)
   have q62 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q59 q61
   have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q2) q63
   have q65 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 q48)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
   have q66 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q62 q64 q65
   have q67 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q66 (@total_bound _ B r _ _ (@Trade.vol_le P))
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   have q69 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 (@RankCircuits.Cash.Proof.epsR ℝ q15 q48)
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   let q71 := RankCircuits.Cash.Proof.pre q4 3 q48
   let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q73 := @RankCircuits.Cash.Proof.ajs ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q72
   have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q73
   have q75 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q67 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q74
   have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := @RankCircuits.Cash.Proof.left1 ℝ _ q50 q37 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36) RankCircuits.Cash.Proof.z q50 q76 (@RankCircuits.Cash.Proof.azr ℝ q15 q50)
   have q78 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q77 (@RankCircuits.Cash.Proof.aj ℝ q15 q50 q35)
   have q79 := @RankCircuits.Cash.Proof.aj ℝ q15 q72 (RankCircuits.Cash.Proof.node q50 q35)
   have q81 := @RankCircuits.Cash.Rules.castNatMul ℝ q15 2 (Scale.T P.s)
   let q82 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q15 q82) rfl
   have q84 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q15 2) (@RankCircuits.Cash.Proof.normAtom ℝ q15 q5) q83
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q48
   have q87 := @RankCircuits.Cash.Proof.normNeg ℝ _ q3 q50 q86 (@RankCircuits.Cash.Proof.normAtom ℝ q15 q3) q85
   let q88 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q82
   have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q81 q84) q87 (@RankCircuits.Cash.Proof.aj ℝ q15 q88 q86)
   have q90 := @RankCircuits.Cash.Proof.sendCmp ℝ q15 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Basket.count r.toBasket) (2 * Scale.T P.s) (@count_le P B r)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q82) rfl
   have q92 := RankCircuits.Cash.Proof.preR q4 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q15 q82)
   have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q92 rfl
   let q94 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 3 q82)
   have q95 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q91 q93 (@RankCircuits.Cash.Proof.aj ℝ q15 q88 q94)
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q48) rfl
   have q97 := RankCircuits.Cash.Proof.preR q4 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q15 q48)
   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
   let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
   have q100 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q96 q98 (@RankCircuits.Cash.Proof.ajs ℝ q15 q86 q99)
   have q101 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.node q88 q99) (RankCircuits.Cash.Proof.node q86 q94)
   have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q15 q88 q99) (@RankCircuits.Cash.Proof.ajs ℝ q15 q94 q86) q101
   have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q100 q102
   have q104 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q105 := Grains.Proof.pre_pos _ 3 _ q12 Grains.Proof.eps_pos
   have q106 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q104 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q105 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q107 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q89 q90) q106 q103
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q82) rfl
   have q110 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q22)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q110 rfl
   have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q92 rfl
   have q113 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q111 q112 (@RankCircuits.Cash.Proof.aj ℝ q15 q35 q94)
   have q114 := @RankCircuits.Cash.Proof.aj ℝ q15 q88 (RankCircuits.Cash.Proof.node q35 q94)
   have q115 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q109 q113 q114
   have q117 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head q4 q5 1000000 _ (@Grains.Proof.tail _ q4 64 _ q11)) 0 1 _ 1 _ _ (Grains.Proof.nil q5) rfl
   have q118 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 3 1 _ 999998 RankCircuits.Cash.Proof.eps q82 q117 rfl
   let q119 := RankCircuits.Cash.Proof.pre q4 3 RankCircuits.Cash.Proof.eps
   let q120 := RankCircuits.Cash.Proof.pre q4 1 q82
   have q121 := Grains.Proof.step _ _ _ q9 q10 0 0 _ 63999872 q119 q120 q118 rfl
   have q122 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047995904 q119 q120 q121 rfl
   have q123 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535868928 q119 q120 q122 rfl
   have q124 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 65535868928 q119 q120 q123 rfl
   let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q120
   have q126 := Grains.Proof.repay 1000000 65535868928 13 q119 q120 (RankCircuits.Cash.Proof.node q125 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q119))
     (Grains.Proof.b_one 1000000 rfl) q124 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q127 := @RankCircuits.Cash.Proof.hpos ℝ q15 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q120) rfl
   have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q15 q119) rfl
   let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q120
   let q131 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q119
   have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@RankCircuits.Cash.Proof.aj ℝ q15 q130 q131)
   have q133 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q126 q127 q132
   have q134 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 0 1 _ 1000001 RankCircuits.Cash.Proof.eps q82 q117 rfl
   have q135 := Grains.Proof.step _ _ _ q9 q10 0 0 _ 64000064 RankCircuits.Cash.Proof.eps q120 q134 rfl
   have q136 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048002048 RankCircuits.Cash.Proof.eps q120 q135 rfl
   have q137 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536065536 RankCircuits.Cash.Proof.eps q120 q136 rfl
   have q138 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 65536065536 RankCircuits.Cash.Proof.eps q120 q137 rfl
   have q139 := Grains.Proof.repay 1000000 65536065536 13 RankCircuits.Cash.Proof.eps q120 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q125) (Grains.Proof.b_one 1000000 rfl) q138 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q125)
   have q140 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q130
   have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) q22 rfl
   have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q141 q128 q140
   have q143 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q139 q127 q142
   have q144 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q120 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q120
   have q146 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q144 (@RankCircuits.Cash.Proof.aj ℝ q15 q145 q131)
   have q147 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q145 q131)
   have q148 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q146 q147
   have q149 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q133 q143 q148
   have q150 := Grains.Proof.pos (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _
     (Grains.Proof.pre_pos _ 1 _ q12 q14) rfl
   have q151 := @RankCircuits.Cash.Proof.aLeaf ℝ q15 q120 (⟨1, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨249999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 249999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q152 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.aj ℝ q15 q125 q131)
   have q153 := @RankCircuits.Cash.Proof.aj ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q125 q131)
   have q154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 q153
   have q155 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q149 q150 q154
   have q157 := fun (q1 : (¬q2 + q3 / q4 ≤ q5 ^ 2 :)) => have q28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q45 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q44 :); have q57 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q45
     (RankCircuits.Cash.Proof.heqMul _ _ _ q56 q52) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q50 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q42 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left0 ℝ _ q37 q35 q50 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q37 q50) (@RankCircuits.Cash.Proof.aj ℝ _ _ q35)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     have q80 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q57 q75 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q78 q79) :);
     have q108 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q107 (@RankCircuits.Cash.Proof.both ℝ _ q72 _ _ _ q88 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q88 q99 q72 _ q88
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q88)) (@RankCircuits.Cash.Proof.both ℝ _ q50 q35 q86 q94 _ _ _ q85 (@RankCircuits.Cash.Proof.aj ℝ _ q35 q94)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q88 _)) :); have q116 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q108 q115 :);
     have q156 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q116 q155 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q125 q131 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q120 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q119 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q156 :)
   exact Classical.byContradiction q157)

/-- Total height debit. -/
def debts (h : P.Heights) := r.total (fun t => t.debt h)
/-- Total payoff. -/
def earnings (p : P.Table) := r.total (Trade.payoff p)

/-- Payoff beats debit by definite margin for every quote and capped heights. -/
def Threat (E : P.Extra) : Prop :=
  ∀ p h, B.Quoted E p → P.Cap h →
    r.debts h + r.bulk / (P.s.G : ℝ)^2 ≤ r.earnings p

end Play
end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
