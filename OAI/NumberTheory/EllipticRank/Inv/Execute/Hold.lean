-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Represents
public import OAI.NumberTheory.EllipticRank.Inv.API.Wiring
public import OAI.NumberTheory.EllipticRank.Inv.Price.Discrepancy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

variable {α β : Shape P.g} {x : State W}

namespace State

/-- Actual position available to spend beyond dormant bill, using hero or native ports. -/
structure Free (x : State W) (a : Bundle P.W α) : Prop where
  special : Special a.slots
  size : a.slots.size ≤ P.s.T^40
  has : x.w.Has (a.slots.prod x.bill.target.slots)

def Heroes (a : Bundle P.W α) : Prop :=
  a.l.All (fun t => t.stamp.hero = true)

theorem Free.available {s : Seal W B} {a : Bundle P.W α} (h : x.Free a)
    (n : s.Near x) {b : Bundle P.W β} (f : s.Frame b) :
    x.w.Has (a.slots.prod b.slots) :=
  h.has.left.combine_special h.special (f.rich n).hero (f.has n)

end State

/-- Weight applied to discrepancy, depending on number of fast execution steps. -/
def weight (P : Palette) (i : ℕ) := P.s.L - i * (P.s.l : ℝ)^2

theorem weight_le (P : Palette) (i) : P.weight i ≤ P.s.L := by unfold weight; (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                               have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast i)
                                                                               have q4 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                               have q5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q4
                                                                               have q6 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps))
                                                                               have q7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 q5 q6
                                                                               have q8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q7 (@RankCircuits.Cash.Rules.natNonneg ℝ q2 i)
                                                                               have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                               have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
                                                                               have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                               have q12 := Grains.Proof.pre_pos _ 2 _ q11 Grains.Proof.eps_pos
                                                                               have q13 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                               have q14 := RankCircuits.Cash.Proof.preB (Nat.cast P.s.l) _ _ _ 1 1 q13
                                                                               have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                               have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
                                                                               have q17 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)
                                                                               have q18 := RankCircuits.Cash.Proof.preR (Nat.cast P.s.l) _ _ _ 2 q17
                                                                               have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                               have q20 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q3 q16 q19
                                                                               have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 2 (RankCircuits.Cash.Proof.pre
                                                                                 (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 P.s.L) (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q21)
                                                                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                               have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre P.s.L 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q24 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 P.s.L) q23
                                                                               have q25 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast P.s.l) 2
                                                                                 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)))
                                                                               have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 q24 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q23 q25)
                                                                               have q28 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps)
                                                                               have q29 := RankCircuits.Cash.Proof.preL (Nat.cast P.s.l) _ _ _ 2 q28
                                                                               have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                                               have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q34 := fun (q1 : (¬P.s.L - Nat.cast i * Nat.cast P.s.l ^ 2 ≤ P.s.L :)) =>
                                                                                 have q27 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                 have q31 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q12 rfl) q27 q30 :);
                                                                                 have q33 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q8 q31 q32 :); (RankCircuits.Cash.Proof.hfalse q33 :)
                                                                               exact Classical.byContradiction q34)

theorem weight_low {i} (le : i ≤ P.s.l^2) : P.s.L / (1 + P.s.disc) ≤ P.weight i := by
  unfold weight; (set_option backward.isDefEq.respectTransparency false in
                  let q2 := P.s.L
                  let q3 := 1 + Scale.disc P.s
                  let q4 : ℝ := Nat.cast P.s.l
                  let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  let q6 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q7 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
                  have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 (@Eq.refl Bool true)
                  have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q8
                  have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q2 q3) q9
                  have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast i)
                  have q12 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                  have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q12) rfl
                  have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q13
                  let q15 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 RankCircuits.Cash.Proof.eps
                  have q16 := RankCircuits.Cash.Proof.preR q4 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ q5 q15)
                  have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                  have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q11 q14 q17
                  let q19 := RankCircuits.Cash.Proof.pre q4 2 q15
                  have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q20) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  let q22 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                  have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q25 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                  let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                  let q27 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                  let q28 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                  let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                  have q30 := @RankCircuits.Cash.Proof.both ℝ _ q26 q27 q28 q29 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q23 q24 q25
                  have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 (RankCircuits.Cash.Proof.normNeg _ _ _ q21 q30) (@RankCircuits.Cash.Proof.right1 ℝ _ q28 q29 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q29)
                    (@RankCircuits.Cash.Proof.aj ℝ _ q28 _))
                  let q34 := q4⁻¹
                  let q35 := RankCircuits.Cash.Proof.pre q34 1 RankCircuits.Cash.Proof.eps
                  have q36 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                  have q37 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q36
                  have q38 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head _ q4 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                  have q39 := Grains.Proof.pre_pos _ 1 _ q38 Grains.Proof.eps_pos
                  let q40 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                  have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q40) rfl
                  have q42 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q35)
                  have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 rfl
                  let q44 := RankCircuits.Cash.Proof.pre q4 1 q35
                  have q45 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                  have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q45
                  have q48 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q35)
                  have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                  let q50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                  have q51 := @RankCircuits.Cash.Proof.ajs ℝ q5 q50 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q52 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q34) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q49 q51
                  have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
                  have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q44) (@Eq.refl Bool true)
                  have q55 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q50
                  have q56 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q50 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q50 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q50) q53 q54 q55
                  have q58 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                  have q59 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q58 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q60 q61 q25
                  have q64 := fun (q33 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1, 0⟩ q35))) => have q47 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q33 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q46 :); have q57 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q47
                    (RankCircuits.Cash.Proof.heqMul _ _ _ q52 q56) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q50 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true))
                    (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q63 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q59 q62 :); (RankCircuits.Cash.Proof.hfalse q63 :)
                  have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q66 q25
                  have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q22) rfl
                  have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q19) (@Eq.refl Bool true)
                  let q70 := RankCircuits.Cash.Proof.pre q2 1 q6
                  have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q70) (@Eq.refl Bool true)
                  let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                  have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q71 q69 (@RankCircuits.Cash.Proof.aj ℝ q5 q72 q29)
                  have q74 := @RankCircuits.Cash.Proof.aj ℝ q5 q28 (RankCircuits.Cash.Proof.node q72 q29)
                  have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q73 q74
                  have q76 := @RankCircuits.Cash.Proof.preR ℝ _ q34 q6 RankCircuits.Cash.Proof.eps q6 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q6)
                  let q77 := RankCircuits.Cash.Proof.pre q34 1 q6
                  have q78 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q6 q35 q77 1 q76
                  have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 (@Eq.refl Bool true)
                  have q80 := RankCircuits.Cash.Proof.preL (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q35)
                  have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 2 q80) (@Eq.refl Bool true)
                  let q82 := RankCircuits.Cash.Proof.pre q2 1 q77
                  let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                  let q84 := RankCircuits.Cash.Proof.pre (Nat.cast i) 1 q35
                  let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 q84)
                  have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q81 (@RankCircuits.Cash.Proof.aj ℝ q5 q83 q85)
                  have q87 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q35)
                  have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 rfl
                  let q89 := RankCircuits.Cash.Proof.pre q2 1 q35
                  let q90 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q89
                  have q91 := @RankCircuits.Cash.Proof.aj ℝ q5 q90 (RankCircuits.Cash.Proof.node q83 q85)
                  have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q86 q91
                  have q93 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q75 q92 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q95 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q34) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q6) rfl
                  have q97 := RankCircuits.Cash.Proof.preL q34 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q6)
                  have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 (@Eq.refl Bool true)
                  let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                  let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                  have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q98 (@RankCircuits.Cash.Proof.aj ℝ q5 q99 q100)
                  have q102 := @RankCircuits.Cash.Proof.ajs ℝ q5 q99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q103 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q99) q100
                  have q104 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q102 q103
                  have q105 := Grains.Proof.invert _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) (Grains.Proof.of_neg_false _ _ q67 q64) q101 q104
                  have q106 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q77 RankCircuits.Cash.Proof.eps q77 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q77)
                  have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q106 (@Eq.refl Bool true)
                  have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q22) rfl
                  have q109 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q6)
                  have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q109 rfl
                  let q111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70
                  have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q110 (@RankCircuits.Cash.Proof.aj ℝ q5 q26 q111)
                  have q113 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q26 q111) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82)
                  have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q107 q113
                  have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q117 := @RankCircuits.Cash.Proof.left0 ℝ _ q72 q29 q111 RankCircuits.Cash.Proof.z q29 q116 (@RankCircuits.Cash.Proof.azl ℝ q5 q29)
                  have q118 := @RankCircuits.Cash.Proof.both ℝ _ q28 (RankCircuits.Cash.Proof.node q72 q29) q26 q111 RankCircuits.Cash.Proof.z q29 q29 q115 q117 (@RankCircuits.Cash.Proof.azl ℝ q5 q29)
                  have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q120 := @RankCircuits.Cash.Proof.left0 ℝ _ q83 q85 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82) RankCircuits.Cash.Proof.z q85 q119 (@RankCircuits.Cash.Proof.azl ℝ q5 q85)
                  have q121 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.aj ℝ q5 q90 q85)
                  have q122 := @RankCircuits.Cash.Proof.aj ℝ q5 q29 (RankCircuits.Cash.Proof.node q90 q85)
                  have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q121 q122
                  have q125 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q89 RankCircuits.Cash.Proof.eps q89 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q89)
                  have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q125 (@Eq.refl Bool true)
                  have q127 := @RankCircuits.Cash.Proof.preB ℝ _ q4 q84 RankCircuits.Cash.Proof.eps q84 2 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q84)
                  have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 (@Eq.refl Bool true)
                  let q129 := RankCircuits.Cash.Proof.pre q4 1 q89
                  let q130 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129
                  let q131 := RankCircuits.Cash.Proof.pre q4 3 q84
                  let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q131
                  have q133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q128 (@RankCircuits.Cash.Proof.ajs ℝ q5 q130 q132)
                  have q134 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q15)
                  have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
                  let q136 := RankCircuits.Cash.Proof.pre q4 3 q15
                  have q137 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136) (RankCircuits.Cash.Proof.node q132 q130)
                  have q138 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q135 q133 q137
                  have q140 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q35)
                  have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q140) rfl
                  have q142 := RankCircuits.Cash.Proof.preR (Nat.cast i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q35)
                  have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 2 q142) (@Eq.refl Bool true)
                  let q144 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q129
                  let q145 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q131
                  have q146 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q141 q143 (@RankCircuits.Cash.Proof.ajs ℝ q5 q144 q145)
                  have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q22) rfl
                  have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q19) (@Eq.refl Bool true)
                  have q149 := @RankCircuits.Cash.Proof.mulR ℝ _ q26 q27 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q28 q29 (RankCircuits.Cash.Proof.node q28 q29) q147 q148
                    (@RankCircuits.Cash.Proof.aj ℝ q5 q28 q29)
                  have q150 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q28 q29) (RankCircuits.Cash.Proof.node q145 q144)
                  have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q146 q150
                  have q153 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge i (P.s.l ^ 2 :) le
                  have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q155 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castNatPow ℝ _ _ _) q14) (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q154) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q156 := RankCircuits.Cash.Proof.certify _ _ _ _ q155 q153
                  have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q12) rfl
                  have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 3 q12) rfl
                  have q159 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q157 q158 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                  have q161 := RankCircuits.Cash.Proof.preR q4 _ _ _ 3 (@RankCircuits.Cash.Proof.epsR ℝ q5 q15)
                  have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q161 rfl
                  let q163 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q136
                  have q164 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q160 q162 (@RankCircuits.Cash.Proof.ajs ℝ q5 q27 q163)
                  let q165 := RankCircuits.Cash.Proof.pre q4 4 RankCircuits.Cash.Proof.eps
                  let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                  let q167 := RankCircuits.Cash.Proof.pre q4 5 RankCircuits.Cash.Proof.eps
                  let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
                  have q169 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q166 q163) (RankCircuits.Cash.Proof.node q27 q168)
                  have q170 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q166 q163) (@RankCircuits.Cash.Proof.ajs ℝ q5 q168 q27) q169
                  have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q164 q170
                  have q172 := Grains.Proof.pre_pos _ 2 _ q38 Grains.Proof.eps_pos
                  have q173 := Grains.Proof.pre_pos _ 3 _ q38 Grains.Proof.eps_pos
                  have q174 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q172 rfl) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q173 rfl) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q175 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q156 q174 q171
                  have q176 := @RankCircuits.Cash.Proof.right0 ℝ _ q27 q168 q29 RankCircuits.Cash.Proof.z q168 q20 (@RankCircuits.Cash.Proof.azl ℝ q5 q168)
                  have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q178 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136) q28 q163 RankCircuits.Cash.Proof.z q28 q177 (@RankCircuits.Cash.Proof.azl ℝ q5 q28)
                  have q179 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q178 (@RankCircuits.Cash.Proof.aj ℝ q5 q166 q28)
                  have q180 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q166 q28) q168
                  have q181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q179 q176 q180
                  have q183 := Grains.Proof.step _ _ _ q38 (@Grains.Proof.head q4 q2 32 _ (@Grains.Proof.tail _ q4 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 1 _ 1 _ _ (Grains.Proof.nil q2) rfl
                  have q184 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ q4 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 5 0 _ 27 RankCircuits.Cash.Proof.eps q22 q183 rfl
                  have q185 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q36 0 0 _ 27 q167 q22 q184 rfl
                  have q186 := Grains.Proof.repay 1000000 27 13 q167 q22 (RankCircuits.Cash.Proof.node q26 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q167))
                    (Grains.Proof.b_one 1000000 rfl) q185 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q26)
                  have q187 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                  have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q22) rfl
                  have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q167) rfl
                  let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q22
                  let q191 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167
                  have q192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q189 (@RankCircuits.Cash.Proof.aj ℝ q5 q190 q191)
                  have q193 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q186 q187 q192
                  have q194 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head _ q4 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 4 0 _ 28 RankCircuits.Cash.Proof.eps q22 q183 rfl
                  have q195 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q36 0 0 _ 28 q165 q22 q194 rfl
                  have q196 := Grains.Proof.repay 1000000 28 13 q165 q22 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q165) q26)
                    (Grains.Proof.b_one 1000000 rfl) q195 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q26)
                  have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q165) rfl
                  let q198 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q165
                  have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q188 (@RankCircuits.Cash.Proof.aj ℝ q5 q198 q190)
                  have q200 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q196 q187 q199
                  have q201 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q22 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                  let q202 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q22
                  have q203 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.aj ℝ q5 q198 q202)
                  have q204 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q198 q202) q191
                  have q205 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q203 q204
                  have q206 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q193 q200 q205
                  have q207 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head q4 q2 32 _ (@Grains.Proof.tail _ q4 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q208 := Grains.Proof.pre_pos _ 1 _ q207 Grains.Proof.eps_pos
                  have q209 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q208 rfl
                  have q210 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q22 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                    (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                  have q211 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q210 (@RankCircuits.Cash.Proof.aj ℝ q5 q198 q26)
                  have q212 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q198 q26) q191
                  have q213 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q211 q212
                  have q214 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q206 q209 q213
                  have q216 := fun (q1 : (¬q2 / q3 ≤ q2 - Nat.cast i * q4 ^ 2 :)) => have q32 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                    have q94 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q32 (Grains.Proof.of_neg_false _ _ q67 q64) q93 :); have q124 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q94
                    (RankCircuits.Cash.Proof.heqMul _ _ _ q105 q114) q123 :); have q139 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q124 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q138 :);
                    have q152 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q139 (RankCircuits.Cash.Proof.heqMul _ _ _ q52 q151) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                    (@RankCircuits.Cash.Proof.right0 ℝ _ q28 q29 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q28) (@RankCircuits.Cash.Proof.aj ℝ _ _ q29)) (@RankCircuits.Cash.Proof.both ℝ _ q132 q130 q145 q144 _ _ _
                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q131 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q129 _ _ (@Eq.refl Bool true)) q25) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                    have q182 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q152 q175 q181 :);
                    have q215 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q182 q214 (@RankCircuits.Cash.Proof.both ℝ _ _ q168 _ q191 _ _ _
                    (@RankCircuits.Cash.Proof.both ℝ _ q166 q28 q198 q26 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q165 _ _ (@Eq.refl Bool true)) q115 q25) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q167 _ _ (@Eq.refl Bool true)) q25) :);
                    (RankCircuits.Cash.Proof.hfalse q215 :)
                  exact Classical.byContradiction q216)

/-- Keep this low: potential plus toll for actual cargo plus weighted discrepancy
between actual and reference. Weight decreases on fast steps. -/
def State.equity (x : State W) (i : ℕ) (a b : Bundle P.W α) :=
  x.pot + a.slots.total toll + P.weight i * x.w.delta a b

namespace Seal
variable {s : Seal W B}

/-- Against *any* reference presentation b of cargo, can present actual holdings
with equity and rate errors within budget and, if required, only hero ports. -/
def Holds (s : Seal W B) (x : State W) (c : P.Cargo) (i : ℕ) (q error : ℝ)
    (must : Prop) : Prop :=
  ∀ {β} (b : Bundle P.W β), s.mask.Represents b c →
    ∃ a, x.Free a ∧ x.equity i a b ≤ q ∧ we a ≤ error ∧ (must → State.Heroes a)

/-- One witness pair suffices: redraw both via wiring without changing discrepancy. -/
theorem holds {c i q error must} (a b : Bundle P.W α)
    (g : s.mask.Represents b c) (f : x.Free a)
    (low : x.equity i a b ≤ q) (err : we a ≤ error) (hero : must → State.Heroes a) :
    s.Holds x c i q error must := by
  intro β d h
  have e := h.unique g
  obtain ⟨p,l,m⟩ := Bundle.relocate (P := Clock.dry) a b d e.symm
  have u : p.slots = a.slots := by rw [Bundle.slots_eq,Bundle.slots_eq,l]
  have v : d.slots.bag = b.slots.bag := by simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,e]
  have diff : x.w.q.diff p d = x.w.q.diff a b := x.sound.cold_same m
  refine ⟨p,⟨by rw [u]; exact f.special,by rw [u]; exact f.size,
    by rw [u]; exact f.has⟩,?_,by rw [we,u]; exact err,?_⟩
  · suffices x.equity i p d = x.equity i a b by exact this.trans_le low
    simp only [State.equity,delta,diff,wr,we,u,SlotList.total_bag,v]
  · intro t; rw [State.Heroes,l]; exact hero t

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
