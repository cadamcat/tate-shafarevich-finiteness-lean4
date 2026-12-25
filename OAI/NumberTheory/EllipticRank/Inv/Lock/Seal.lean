-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.API.Functor
public import OAI.NumberTheory.EllipticRank.Inv.Lock.Score
public import OAI.NumberTheory.EllipticRank.Inv.Lock.Peel
public import OAI.NumberTheory.EllipticRank.Inv.Atom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

/-- Snapshot prepared for the whole book:
abundance, split correlations and calm cold atom prices over a large ball;
moderate potential nearly minimal under gap-zero transitions. -/
structure Seal (W : Bank E) (B : P.Book) where
  mask : P.Mask
  base : State W
  tower : Tower B.toCabinet mask base ((P.s.T : ℝ)^300)
  low : base.pot ≤ (P.s.R : ℝ)^30
  calm {A} : A ∈ B.atoms none → Calm mask base ((P.s.T : ℝ)^300) A
  minimum {x : State W} : base.w.Gap 0 x.w → base.pot ≤ x.pot + 1

namespace Seal
variable {B : P.Book}

/-- Wide working envelope. The main route itself will be much narrower. -/
def Near (s : Seal W B) (x : State W) : Prop :=
  s.base.Below ((P.s.T : ℝ)^200) x

theorem near_base (s : Seal W B) : s.Near s.base :=
  s.base.below_refl.mono (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : ℝ := Nat.cast (Scale.T P.s)
                              have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                              have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                              have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                              have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                              have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                              have q11 := Grains.Proof.pre_pos _ 200 _ q10 Grains.Proof.eps_pos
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
                              have q30 := RankCircuits.Cash.Proof.preB q2 _ _ _ 100 100 q13
                              have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                              have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q31
                              have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 200 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q12) (RankCircuits.Cash.Proof.normNeg _ _ _ q32 q33) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                              have q36 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q2 200 RankCircuits.Cash.Proof.eps)
                              have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
                              have q39 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                              have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q42 := fun (q1 : (¬0 ≤ q2 ^ 200 :)) => have q35 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                have q38 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q35 q37 :); have q41 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q38 q39 q40 :); (RankCircuits.Cash.Proof.hfalse q41 :)
                              exact Classical.byContradiction q42))

variable {s : Seal W B} {x y : State W}

namespace Near

variable (h : s.Near x)
include h

theorem below : s.base.Below ((P.s.T : ℝ)^200) x := h

theorem safe : x.Safe := by
  unfold State.Safe
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Scale.R P.s)
   let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (State.pot x)
   have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
   have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q5) rfl
   have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q6
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q5) rfl
   have q9 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q7 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q5) rfl
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q5) rfl
   have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) q11
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q5) rfl
   have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q5) rfl
   have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q15
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q5) rfl
   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q5) rfl
   have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
   let q21 := RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps
   have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 (RankCircuits.Cash.Proof.normNeg _ _ _ q20 q22) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q25 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (State.pot s.base)
   let q26 : ℝ := Nat.cast (Scale.T P.s)
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 2 1 q5) rfl
   have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q5) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q26) q27
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 3 3 q5) rfl
   have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 6 6 q5) rfl
   have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 12 12 q5) rfl
   have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 24 1 q5) rfl
   have q36 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q34 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q26) q35
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 25 25 q5) rfl
   have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 50 50 q5) rfl
   have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q39
   have q41 := RankCircuits.Cash.Proof.preB q26 _ _ _ 100 100 q5
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q42
   have q44 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q25 q43 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (State.pot x) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q44 (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q45) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q47 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 (State.Below.pot (below h))
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q5) rfl
   have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 6 _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2)
     (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 6 1 q5) rfl)) q49
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q5) rfl
   have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q51
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q5) rfl
   have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q53
   have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (State.pot s.base) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q56 := RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps
   have q57 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q56) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (State.pot s.base) 1 RankCircuits.Cash.Proof.eps))
   have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q54 (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q55) q57
   have q59 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q58 (@low P E W B s)
   have q61 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q62 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q61
   have q63 := Grains.Proof.lower _ _ _ q62 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q64 := Grains.Proof.lower _ _ _ q63 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q65 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q66 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q67 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q64 q65) (Grains.Proof.head _ _ _ _ q66)
   have q68 := Grains.Proof.lower _ _ _ q67 (@Grains.Proof.head _ q26 1000000 _ (@Grains.Proof.tail _ _ 64 _ q66))
   have q69 := Grains.Proof.lower _ _ _ q68 (@Grains.Proof.head q26 _ 1000000 _ (@Grains.Proof.tail _ q26 1000000 _ (@Grains.Proof.tail _ _ 64 _ q66)))
   have q70 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q26 _ 1000000 _ (@Grains.Proof.tail _ q26 1000000 _ (@Grains.Proof.tail _ _ 64 _ q66)))
   have q71 := Grains.Proof.step _ _ _ q69 q70 30 100 _ 70 _ _ (Grains.Proof.nil q2) rfl
   have q72 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head q26 _ 1000000 _ (@Grains.Proof.tail _ q26 1000000 _ (@Grains.Proof.tail _ _ 64 _ q66))) 0 0 _ 70000000 q56 q21 q71 rfl
   have q73 := Grains.Proof.step _ _ _ q67 (@Grains.Proof.head _ q26 1000000 _ (@Grains.Proof.tail _ _ 64 _ q66)) 0 0 _ 70000000000000 q56 q21 q72 rfl
   have q74 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q64 q65) (Grains.Proof.head _ _ _ _ q66) 0 0 _ 70000000000000000000 q56 q21 q73 rfl
   have q75 := Grains.Proof.step _ _ _ q64 q65 0 0 _ 4480000000000000000000 q56 q21 q74 rfl
   have q76 := Grains.Proof.step _ _ _ q63 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 143360000000000000000000 q56 q21 q75 rfl
   have q77 := Grains.Proof.step _ _ _ q62 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 4587520000000000000000000 q56 q21 q76 rfl
   have q78 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 4587520000000000000000000 q56 q21 q77 rfl
   let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   have q80 := Grains.Proof.repay 1000000 4587520000000000000000000 13 q56 q21 (RankCircuits.Cash.Proof.node q79 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q56))
     (Grains.Proof.b_one 1000000 rfl) q78 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q81 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q3 q21) rfl
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q56) rfl
   have q84 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
   have q85 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q82 q83 q84
   have q86 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q80 q81 q85
   have q87 := Grains.Proof.step _ _ _ q69 q70 0 100 _ 100 _ _ (Grains.Proof.nil q2) rfl
   have q88 := Grains.Proof.step _ _ _ q68 (@Grains.Proof.head q26 _ 1000000 _ (@Grains.Proof.tail _ q26 1000000 _ (@Grains.Proof.tail _ _ 64 _ q66))) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q21 q87 rfl
   have q89 := Grains.Proof.step _ _ _ q67 (@Grains.Proof.head _ q26 1000000 _ (@Grains.Proof.tail _ _ 64 _ q66)) 200 0 _ 99999999999800 RankCircuits.Cash.Proof.eps q21 q88 rfl
   let q90 := RankCircuits.Cash.Proof.pre q26 200 RankCircuits.Cash.Proof.eps
   have q91 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q64 q65) (Grains.Proof.head _ _ _ _ q66) 0 0 _ 99999999999800000000 q90 q21 q89 rfl
   have q92 := Grains.Proof.step _ _ _ q64 q65 0 0 _ 6399999999987200000000 q90 q21 q91 rfl
   have q93 := Grains.Proof.step _ _ _ q63 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 204799999999590400000000 q90 q21 q92 rfl
   have q94 := Grains.Proof.step _ _ _ q62 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553599999986892800000000 q90 q21 q93 rfl
   have q95 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q61 0 0 _ 6553599999986892800000000 q90 q21 q94 rfl
   have q96 := Grains.Proof.repay 1000000 6553599999986892800000000 13 q90 q21 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q90) q79)
     (Grains.Proof.b_one 1000000 rfl) q95 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ q79)
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q90) rfl
   have q98 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21)
   have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q82 q98
   have q100 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 q81 q99
   have q101 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q21 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q102 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21)
   have q103 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q101 q102
   have q104 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q21)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
   have q105 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q103 q104
   have q106 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q86 q100 q105
   have q107 := Grains.Proof.pre_pos _ 100 _ (Grains.Proof.lower _ _ _ q69 q70) Grains.Proof.eps_pos
   have q108 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q107 rfl
   have q109 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q21 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q110 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q79
   have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 q110
   have q112 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90) q79) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
   have q113 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q111 q112
   have q114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q106 q108 q113
   have q116 := fun (q1 : (¬State.pot x ≤ q2 ^ 100 :)) => have q24 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
     have q48 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q24 q47 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q45
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q60 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q48 q59 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) q55 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q115 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q60 q114
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q79 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q90 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q21 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q56 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q115 :)
   exact Classical.byContradiction q116)

theorem full : s.base.Below ((P.s.T : ℝ)^300) x := h.below.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : ℝ := Nat.cast (Scale.T P.s)
                                                                     have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                     have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                                     have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                     have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                                     have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                                                                     have q11 := Grains.Proof.pre_pos _ 200 _ q10 Grains.Proof.eps_pos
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
                                                                     have q30 := RankCircuits.Cash.Proof.preB q2 _ _ _ 100 100 q13
                                                                     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                                     have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q31
                                                                     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q13) rfl
                                                                     have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 2 _ _ q15 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                       (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 2 q13) rfl)) q33
                                                                     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q13) rfl
                                                                     have q36 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q34 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q35
                                                                     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q13) rfl
                                                                     have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
                                                                     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q13) rfl
                                                                     have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q39
                                                                     have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q13) rfl
                                                                     have q42 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q41
                                                                     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q13) rfl
                                                                     have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q42 q43
                                                                     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q13) rfl
                                                                     have q46 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q45
                                                                     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q13) rfl
                                                                     have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
                                                                     have q49 := RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q13
                                                                     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                                                     have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q50
                                                                     have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q32 (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q52) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                     have q55 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q2 200 RankCircuits.Cash.Proof.eps)
                                                                     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                                                     have q57 := RankCircuits.Cash.Proof.preB q2 _ _ _ 200 100 q13
                                                                     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q57 rfl
                                                                     have q59 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q56 q58 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                     have q61 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 100 _ 100 _ _ (Grains.Proof.nil q2) rfl
                                                                     let q62 := RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps
                                                                     have q63 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 100000000 RankCircuits.Cash.Proof.eps q62 q61 rfl
                                                                     have q64 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 6400000000 RankCircuits.Cash.Proof.eps q62 q63 rfl
                                                                     have q65 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s))))) 0 0 _ 204800000000 RankCircuits.Cash.Proof.eps q62 q64 rfl
                                                                     have q66 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s)))) 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q62 q65 rfl
                                                                     have q67 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 6553600000000 RankCircuits.Cash.Proof.eps q62 q66 rfl
                                                                     have q68 := Grains.Proof.repay 1000000 6553600000000 13 RankCircuits.Cash.Proof.eps q62 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62))
                                                                       (Grains.Proof.b_one 1000000 rfl) q67 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                     have q69 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                     have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q13 rfl
                                                                     have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q62) rfl
                                                                     have q72 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q62)
                                                                     have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q72
                                                                     have q74 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q68 q69 q73
                                                                     have q75 := Grains.Proof.pre_pos _ 100 _ q10 Grains.Proof.eps_pos
                                                                     have q76 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q75 rfl
                                                                     have q77 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q62 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 0⟩) rfl
                                                                     have q78 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62)
                                                                     have q79 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q74 q76 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q77 q78)
                                                                     have q81 := fun (q1 : (¬q2 ^ 200 ≤ q2 ^ 300 :)) => have q54 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q53
                                                                       (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q60 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q54 q59 :);
                                                                       have q80 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q60 q79 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q62 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                       (RankCircuits.Cash.Proof.hfalse q80 :)
                                                                     exact Classical.byContradiction q81))

theorem ready : Ready B.toCabinet s.mask x ((P.s.T : ℝ)^300) := s.tower.below h.full

theorem value_le {A} (a : A ∈ B.atoms none) (g : s.Near y) :
    x.value s.mask A ≤ y.value s.mask A + (P.s.F : ℝ)⁻¹ :=
  s.calm a h.full g.full

/-- Peel lower bound from prices in the full envelope. -/
theorem peel {ι : Type} [Fintype ι] (A : ι → Cold P)
    (rich : x.w.Rich ((P.s.T : ℝ)^300) (Block.pi A).slots)
    (size : (Block.pi A).slots.size ≤ P.s.T^170)
    (f : ι → ℝ)
    (price : ∀ i y, s.base.Below ((P.s.T : ℝ)^300) y → f i ≤ y.w.cold (A i)) :
    ∑ i, f i ≤ x.w.cold (.pi A) :=
  h.safe.peel_pi (d := (P.s.T : ℝ)^170) (r := (P.s.T : ℝ)^180) A
    (rich.mono (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 : ℝ := Nat.cast (Scale.T P.s)
                    have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                    have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                    have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                    have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                    have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                    have q11 := Grains.Proof.pre_pos _ 170 _ q10 Grains.Proof.eps_pos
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
                    have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q13) rfl
                    have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                    have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 1 q13) rfl
                    have q25 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q24
                    have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 21 21 q13) rfl
                    have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                    have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 42 42 q13) rfl
                    have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                    have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 84 1 q13) rfl
                    have q31 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q30
                    have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 85 85 q13) rfl
                    have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                    have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q13) rfl
                    have q35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 4 _ _ q17 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 4 4 q13) rfl))
                      (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q34
                    have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q13) rfl
                    have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
                    have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q13) rfl
                    have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q38
                    have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q13) rfl
                    have q41 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q40
                    have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q13) rfl
                    have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                    have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q13) rfl
                    have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q44
                    have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q13) rfl
                    have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q46
                    have q48 := RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q13
                    have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                    have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q49
                    have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q33 (RankCircuits.Cash.Proof.normNeg _ _ _ q50 q51) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q54 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q2 170 RankCircuits.Cash.Proof.eps)
                    have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                    have q56 := RankCircuits.Cash.Proof.preB q2 _ _ _ 170 130 q13
                    have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q56 rfl
                    have q58 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q55 q57 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q60 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 130 _ 130 _ _ (Grains.Proof.nil q2) rfl
                    let q61 := RankCircuits.Cash.Proof.pre q2 130 RankCircuits.Cash.Proof.eps
                    have q62 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 130000000 RankCircuits.Cash.Proof.eps q61 q60 rfl
                    have q63 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 8320000000 RankCircuits.Cash.Proof.eps q61 q62 rfl
                    have q64 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                      (Scale.grain P.s))))) 0 0 _ 266240000000 RankCircuits.Cash.Proof.eps q61 q63 rfl
                    have q65 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 8519680000000 RankCircuits.Cash.Proof.eps q61 q64 rfl
                    have q66 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 8519680000000 RankCircuits.Cash.Proof.eps q61 q65 rfl
                    have q67 := Grains.Proof.repay 1000000 8519680000000 13 RankCircuits.Cash.Proof.eps q61 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61)) (Grains.Proof.b_one 1000000 rfl) q66 rfl
                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q68 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                    have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q13 rfl
                    have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q61) rfl
                    have q71 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                      ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q61)
                    have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71
                    have q73 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q67 q68 q72
                    have q74 := Grains.Proof.pre_pos _ 130 _ q10 Grains.Proof.eps_pos
                    have q75 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q74 rfl
                    have q76 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q61 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                    have q77 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q61)
                    have q78 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q73 q75 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q76 q77)
                    have q80 := fun (q1 : (¬q2 ^ 170 ≤ q2 ^ 300 :)) => have q53 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q52 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                      have q59 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q53 q58 :); have q79 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q59 q78
                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q61 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                      (RankCircuits.Cash.Proof.hfalse q79 :)
                    exact Classical.byContradiction q80))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1
                                                                let q2 := SlotList.size (Block.slots (Block.pi A))
                                                                let q3 : ℝ := Nat.cast (Scale.T P.s)
                                                                let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
                                                                have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q6) rfl
                                                                have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q7
                                                                have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q6) rfl
                                                                have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q6) rfl
                                                                have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q10
                                                                have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q6) rfl
                                                                have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
                                                                have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q6) rfl
                                                                have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q13 q14
                                                                have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 1 q6) rfl
                                                                have q17 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q16
                                                                have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 21 21 q6) rfl
                                                                have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                                                have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 42 42 q6) rfl
                                                                have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                                                have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 84 1 q6) rfl
                                                                have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q22
                                                                have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 85 85 q6) rfl
                                                                have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                                                have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q3 170 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q26) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                have q29 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (Scale.T P.s ^ 170 :) size
                                                                have q30 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.T P.s) 170
                                                                have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                have q32 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 170 RankCircuits.Cash.Proof.eps))
                                                                  (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps))
                                                                have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q30 q25) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q31) q32
                                                                have q35 := fun (q1 : (¬Nat.cast q2 ≤ q3 ^ 170 :)) => have q28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27
                                                                  (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q34 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q28 (RankCircuits.Cash.Proof.certify _ _ _ _ q33 q29)
                                                                  (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q31 (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                  (RankCircuits.Cash.Proof.hfalse q34 :)
                                                                exact Classical.byContradiction q35)) (by 
                                             (set_option backward.isDefEq.respectTransparency false in
                                              let q2 : ℝ := Nat.cast (Scale.T P.s)
                                              let q3 : ℝ := Nat.cast P.s.M
                                              have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                              have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                                              have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                              have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
                                              have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head q3 q2 1000000 _ (@Grains.Proof.tail _ q3 64 _ q9))
                                              have q12 := Grains.Proof.pre_pos _ 170 _ q11 Grains.Proof.eps_pos
                                              let q13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have q14 := @RankCircuits.Cash.Proof.epsL ℝ q13 RankCircuits.Cash.Proof.eps
                                              have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q14) rfl
                                              have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q15
                                              have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q14) rfl
                                              have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                              have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q14) rfl
                                              have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q19
                                              have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q14) rfl
                                              have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                              have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q14) rfl
                                              have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                              have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 1 q14) rfl
                                              have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q25
                                              have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 21 21 q14) rfl
                                              have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                                              have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 42 42 q14) rfl
                                              have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                                              have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 84 1 q14) rfl
                                              have q32 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q30 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q31
                                              have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 85 85 q14) rfl
                                              have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
                                              have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q14) rfl
                                              have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3))
                                                (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 q14) rfl)) q35
                                              have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q14) rfl
                                              have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q37
                                              have q39 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre q2 170 RankCircuits.Cash.Proof.eps)
                                              have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 5 q39) rfl
                                              have q41 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q34 q38 q40
                                              have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 11 11 q14) rfl
                                              have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 10 _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2)
                                                (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 10 1 q14) rfl)) q42
                                              have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 22 22 q14) rfl
                                              have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q43 q44
                                              have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 44 1 q14) rfl
                                              have q47 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q46
                                              have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 45 45 q14) rfl
                                              have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q48
                                              have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 90 90 q14) rfl
                                              have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q50
                                              have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre q2 180 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q52) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 170 10 q14) rfl
                                              have q56 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q55 q40 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              have q58 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head q3 q2 1000000 _ (@Grains.Proof.tail _ q3 64 _ q9)) 0 10 _ 10 _ _ (Grains.Proof.nil q2) rfl
                                              let q59 := RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps
                                              have q60 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 5 0 _ 9999995 RankCircuits.Cash.Proof.eps q59 q58 rfl
                                              let q61 := RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps
                                              have q62 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 639999680 q61 q59 q60 rfl
                                              have q63 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                (Scale.grain P.s))))) 0 0 _ 20479989760 q61 q59 q62 rfl
                                              have q64 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 655359672320 q61 q59 q63 rfl
                                              have q65 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 655359672320 q61 q59 q64 rfl
                                              have q66 := Grains.Proof.repay 1000000 655359672320 13 q61 q59 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q61)) (Grains.Proof.b_one 1000000 rfl) q65 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              have q67 := @RankCircuits.Cash.Proof.hpos ℝ q13 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                              have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q59) rfl
                                              have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q61) rfl
                                              have q70 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q59)
                                                (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61)
                                              have q71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q68 q69 q70
                                              have q72 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q66 q67 q71
                                              have q73 := Grains.Proof.pre_pos _ 10 _ q11 Grains.Proof.eps_pos
                                              have q74 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q73 rfl
                                              have q75 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q59 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                              have q76 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q61)
                                              have q77 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q72 q74 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q75 q76)
                                              have q79 := fun (q1 : (¬q2 ^ 170 * q3 ^ 5 ≤ q2 ^ 180 :)) => have q54 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q53 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                have q57 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q12 rfl) q54 q56 :); have q78 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q77
                                                (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q59 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q61 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                (RankCircuits.Cash.Proof.hfalse q78 :)
                                              exact Classical.byContradiction q79)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         let q2 : ℝ := Nat.cast (Scale.T P.s)
                                                                                         let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                         have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                         have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q4) rfl
                                                                                         have q6 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q5
                                                                                         have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q4) rfl
                                                                                         have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q4) rfl
                                                                                         have q9 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q6 q7) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q8
                                                                                         have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q4) rfl
                                                                                         have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 1 q4) rfl
                                                                                         have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10)
                                                                                           (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q11
                                                                                         have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 11 11 q4) rfl
                                                                                         have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                                                                         have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 22 22 q4) rfl
                                                                                         have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                                                                         have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 44 1 q4) rfl
                                                                                         have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q17
                                                                                         have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 45 45 q4) rfl
                                                                                         have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                                                         have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 90 90 q4) rfl
                                                                                         have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                                                                         have q23 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Scale.H P.s)
                                                                                         let q24 := RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps
                                                                                         have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                         let q26 := RankCircuits.Cash.Proof.pre q2 180 RankCircuits.Cash.Proof.eps
                                                                                         have q27 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                                                                                         have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q22 (RankCircuits.Cash.Proof.normNeg _ _ _ q23 q25) q27
                                                                                         have q30 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                                         have q31 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q30
                                                                                         have q32 := Grains.Proof.lower _ _ _ q31 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                                         have q33 := Grains.Proof.lower _ _ _ q32 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                           (Scale.grain P.s)))))
                                                                                         have q34 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                           (Scale.grain P.s)))))
                                                                                         have q35 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                           (Scale.grain P.s)))))
                                                                                         have q36 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q33 q34) (Grains.Proof.head _ _ _ _ q35)
                                                                                         have q37 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q35))
                                                                                         have q38 := Grains.Proof.lower _ _ _ q37 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q35)))
                                                                                         have q39 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q35)))
                                                                                         have q40 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q35)))
                                                                                         have q41 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q38 q39) (Grains.Proof.head _ _ _ _ q40) 0 1 _ 1 _ _ (Grains.Proof.nil (Scale.H P.s)) rfl
                                                                                         have q42 := Grains.Proof.step _ _ _ q38 q39 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q24 q41 rfl
                                                                                         have q43 := Grains.Proof.step _ _ _ q37 (@Grains.Proof.head q2 _ 1000000 _ (@Grains.Proof.tail _ q2 1000000 _
                                                                                           (@Grains.Proof.tail _ _ 64 _ q35))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q24 q42 rfl
                                                                                         have q44 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ q2 1000000 _
                                                                                           (@Grains.Proof.tail _ _ 64 _ q35)) 180 0 _ 999999999999999820 RankCircuits.Cash.Proof.eps q24 q43 rfl
                                                                                         have q45 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q33 q34) (Grains.Proof.head _ _ _ _ q35) 0 0 _ 999999999999999820000000 q26 q24 q44 rfl
                                                                                         have q46 := Grains.Proof.step _ _ _ q33 q34 0 0 _ 63999999999999988480000000 q26 q24 q45 rfl
                                                                                         have q47 := Grains.Proof.step _ _ _ q32 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                           (Scale.grain P.s))))) 0 0 _ 2047999999999999631360000000 q26 q24 q46 rfl
                                                                                         have q48 := Grains.Proof.step _ _ _ q31 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                           (Scale.grain P.s)))) 0 0 _ 65535999999999988203520000000 q26 q24 q47 rfl
                                                                                         have q49 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                                           (@Scale.grain _))) 0 0 _ 65535999999999988203520000000 q26 q24 q48 rfl
                                                                                         have q50 := Grains.Proof.repay 1000000 65535999999999988203520000000 13 q26 q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24))
                                                                                           (Grains.Proof.b_one 1000000 rfl) q49 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                         have q51 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                         have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q26) rfl
                                                                                         have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q24) rfl
                                                                                         have q54 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (RankCircuits.Cash.Proof.leaf
                                                                                           ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q24)
                                                                                         have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q53 q54
                                                                                         have q56 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q50 q51 q55
                                                                                         have q57 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q38 q39) (Grains.Proof.head _ _ _ _ q40)
                                                                                         have q58 := Grains.Proof.pre_pos _ 1 _ q57 Grains.Proof.eps_pos
                                                                                         have q59 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q58 rfl
                                                                                         have q60 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q24 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                           (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                           (⟨1, 0, 0⟩) rfl
                                                                                         have q61 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q26) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
                                                                                         have q62 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q56 q59 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q60 q61)
                                                                                         have q64 := fun (q1 : (¬q2 ^ 180 ≤ Scale.H P.s :)) => have q29 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q28
                                                                                           (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q63 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 q62
                                                                                           (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q24 _ _ rfl)
                                                                                           (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q63 :)
                                                                                         exact Classical.byContradiction q64)) f
    (fun i z c => price i z ((h.below.trans c).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : ℝ := Nat.cast (Scale.T P.s)
                                                         have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                         have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                         have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                         have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                         have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                                                         have q11 := Grains.Proof.pre_pos _ 180 _ q10 Grains.Proof.eps_pos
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
                                                         have q30 := RankCircuits.Cash.Proof.preB q2 _ _ _ 100 100 q13
                                                         have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                         have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q31
                                                         have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q13) rfl
                                                         have q34 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 2 _ _ q15 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 2 q13) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q33
                                                         have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q13) rfl
                                                         have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
                                                         have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 1 q13) rfl
                                                         have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q37
                                                         have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 11 11 q13) rfl
                                                         have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q39
                                                         have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 22 22 q13) rfl
                                                         have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                                                         have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 44 1 q13) rfl
                                                         have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q43
                                                         have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 45 45 q13) rfl
                                                         have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
                                                         have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 90 90 q13) rfl
                                                         have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
                                                         have q49 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q32 q48 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q13) rfl
                                                         have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 2 _ _ q15 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 2 q13) rfl)) q50
                                                         have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q13) rfl
                                                         have q53 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q52
                                                         have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q13) rfl
                                                         have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q54
                                                         have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q13) rfl
                                                         have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q56
                                                         have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q13) rfl
                                                         have q59 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q58
                                                         have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q13) rfl
                                                         have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
                                                         have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q13) rfl
                                                         have q63 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q62
                                                         have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q13) rfl
                                                         have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q64
                                                         have q66 := RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q13
                                                         have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                                         have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q67
                                                         have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q49 (RankCircuits.Cash.Proof.normNeg _ _ _ q68 q69) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                         have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 180 20 q13) rfl
                                                         have q73 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q2 180 RankCircuits.Cash.Proof.eps)
                                                         have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                                                         have q75 := RankCircuits.Cash.Proof.preB q2 _ _ _ 180 120 q13
                                                         have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q75 rfl
                                                         have q77 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q74 q76 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have q78 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 180 RankCircuits.Cash.Proof.eps))
                                                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                           (RankCircuits.Cash.Proof.pre q2 200 RankCircuits.Cash.Proof.eps))
                                                         have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q77 q72 q78
                                                         have q81 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 20 120 _ 100 _ _ (Grains.Proof.nil q2) rfl
                                                         let q82 := RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps
                                                         let q83 := RankCircuits.Cash.Proof.pre q2 120 RankCircuits.Cash.Proof.eps
                                                         have q84 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 100000000 q82 q83 q81 rfl
                                                         have q85 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 6400000000 q82 q83 q84 rfl
                                                         have q86 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s))))) 0 0 _ 204800000000 q82 q83 q85 rfl
                                                         have q87 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553600000000 q82 q83 q86 rfl
                                                         have q88 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 6553600000000 q82 q83 q87 rfl
                                                         let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                                                         have q90 := Grains.Proof.repay 1000000 6553600000000 13 q82 q83 (RankCircuits.Cash.Proof.node q89 (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q82)) (Grains.Proof.b_one 1000000 rfl) q88 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                         have q91 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                         have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q83) rfl
                                                         have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q82) rfl
                                                         have q94 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q83)
                                                           (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82)
                                                         have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 q94
                                                         have q96 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q90 q91 q95
                                                         have q97 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 120 _ 120 _ _ (Grains.Proof.nil q2) rfl
                                                         have q98 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 120000000 RankCircuits.Cash.Proof.eps q83 q97 rfl
                                                         have q99 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 7680000000 RankCircuits.Cash.Proof.eps q83 q98 rfl
                                                         have q100 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s))))) 0 0 _ 245760000000 RankCircuits.Cash.Proof.eps q83 q99 rfl
                                                         have q101 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s)))) 0 0 _ 7864320000000 RankCircuits.Cash.Proof.eps q83 q100 rfl
                                                         have q102 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 7864320000000 RankCircuits.Cash.Proof.eps q83 q101 rfl
                                                         have q103 := Grains.Proof.repay 1000000 7864320000000 13 RankCircuits.Cash.Proof.eps q83 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q89) (Grains.Proof.b_one 1000000 rfl) q102 rfl
                                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ q89)
                                                         have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q13 rfl
                                                         have q105 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                           ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q83)
                                                         have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q92 q105
                                                         have q107 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q103 q91 q106
                                                         have q108 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q83 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                         have q109 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                           ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q83)
                                                         have q110 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q108 q109
                                                         have q111 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                           ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q83)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q82)
                                                         have q112 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q110 q111
                                                         have q113 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q96 q107 q112
                                                         have q114 := Grains.Proof.pre_pos _ 120 _ q10 Grains.Proof.eps_pos
                                                         have q115 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q114 rfl
                                                         have q116 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q89
                                                         have q117 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q83 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                         have q118 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q117 q116
                                                         have q119 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q89) (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1, 0⟩ q82)
                                                         have q120 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q118 q119
                                                         have q121 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q113 q115 q120
                                                         have q123 := fun (q1 : (¬q2 ^ 200 + q2 ^ 180 ≤ q2 ^ 300 :)) => have q71 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q70
                                                           (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q80 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q71 q79 :);
                                                           have q122 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 q121 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q89 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q83 _ _ rfl)
                                                           (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q82 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q122 :)
                                                         exact Classical.byContradiction q123))))

/-- Near-additivity on cold atoms. Lower bound by peeling using calmness. -/
theorem atoms {ι : Type} [Fintype ι] {A : ι → P.QueryBlock}
    (atom : ∀ i, A i ∈ B.atoms none)
    (card : Fintype.card ι ≤ P.s.T^150) :
    |x.value s.mask (.pi A) - ∑ i, x.value s.mask (A i)| ≤ 1 / (P.s.T : ℝ)^400 := by
  let a i := (A i).map s.mask.play
  have e := Block.map_pi s.mask.play A
  have rich := (h.ready.rich (B.pi_fits atom)).sub e.symm.bag.le
  have size : (Block.pi a).slots.size ≤ P.s.T^170 :=
    Nat.le_trans (SlotList.size_mono e.symm.bag.le)
      (show (Block.pi A).slots.size ≤ _ by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            let q2 := SlotList.size (Block.slots (Block.pi A))
                                            let q3 := Scale.T P.s
                                            let q4 := q3 ^ 170
                                            let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q2)
                                            have q7 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                            let q8 : ℝ := Nat.cast q3
                                            have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 1 1 q7) rfl
                                            have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q9
                                            have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 2 2 q7) rfl
                                            have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q10 q11
                                            have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 4 1 q7) rfl
                                            have q14 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q13
                                            have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 5 5 q7) rfl
                                            have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                            have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 10 10 q7) rfl
                                            have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                            have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 20 1 q7) rfl
                                            have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q19
                                            have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 21 21 q7) rfl
                                            have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                            have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 42 42 q7) rfl
                                            have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                            have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 84 1 q7) rfl
                                            have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q25
                                            have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 85 85 q7) rfl
                                            have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                                            have q29 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 170) q28
                                            have q30 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q29 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                            have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q32 := RankCircuits.Cash.Proof.pre q8 170 RankCircuits.Cash.Proof.eps
                                            have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q34 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                            have q35 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q33 q34
                                            have q36 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps) _ _ q30 q35
                                            have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q36 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                            have q39 := @RankCircuits.Cash.Rules.castNatMul ℝ q5 (Fintype.card ι) (P.s.M ^ 5 :)
                                            have q40 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Fintype.card ι))
                                            let q41 : ℝ := Nat.cast P.s.M
                                            have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q41 _ _ _ 2 2 q7) rfl
                                            have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                                              (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q7) rfl)) q42
                                            have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q41 _ _ _ 4 1 q7) rfl
                                            have q45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q41) q44
                                            have q46 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 P.s.M 5) q45
                                            have q47 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card ι)) 1 RankCircuits.Cash.Proof.eps)
                                            have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q41 _ _ _ 5 q47) rfl
                                            have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q40 q46 q48
                                            have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q51 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q41 5 (RankCircuits.Cash.Proof.pre (Nat.cast
                                              (Fintype.card ι)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps))
                                            have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q39 q49) (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q50) q51
                                            have q53 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Block.slots (Block.pi A))) (Fintype.card ι * P.s.M ^ 5 :)
                                              (Book.pi_size _ atom)
                                            have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 8 1 q7) rfl
                                            have q56 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q8 4 _ _ q12 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                              (@RankCircuits.Cash.Proof.preB ℝ _ q8 _ _ _ 4 4 q7) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q55
                                            have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 9 9 q7) rfl
                                            have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q57
                                            have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 18 18 q7) rfl
                                            have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q59
                                            have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 36 1 q7) rfl
                                            have q62 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q61
                                            have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 37 37 q7) rfl
                                            have q64 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q63
                                            have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 74 1 q7) rfl
                                            have q66 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q64 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q8) q65
                                            have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q8 _ _ _ 75 75 q7) rfl
                                            have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q67
                                            have q69 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 150) q68
                                            have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card ι)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q71 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q8 150 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                              (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card ι)) 1 RankCircuits.Cash.Proof.eps))
                                            have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q69 (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q70) q71
                                            have q73 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card ι) (q3 ^ 150 :) card
                                            have q74 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                            have q75 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q74
                                            have q76 := Grains.Proof.lower _ _ _ q75 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                            have q77 := Grains.Proof.lower _ _ _ q76 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q78 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q79 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                            have q80 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q77 q78) (Grains.Proof.head _ _ _ _ q79)
                                            have q81 := Grains.Proof.pre_pos _ 5 _ q80 Grains.Proof.eps_pos
                                            have q82 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre q8 150 RankCircuits.Cash.Proof.eps)
                                            have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q41 _ _ _ 5 q82) rfl
                                            have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q41 _ _ _ 5 q47) rfl
                                            let q85 := RankCircuits.Cash.Proof.pre q41 5 (RankCircuits.Cash.Proof.pre q8 150 RankCircuits.Cash.Proof.eps)
                                            have q86 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q41 5 (RankCircuits.Cash.Proof.pre
                                              (Nat.cast (Fintype.card ι)) 1 RankCircuits.Cash.Proof.eps)))
                                            have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q83 q84 q86
                                            have q88 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q72 q73) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q81 rfl) q87
                                            have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q41 5 (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card ι)) 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q90 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                                            have q91 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                                            have q92 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q89 q90) q91
                                            have q93 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32))
                                              (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85)
                                            have q95 := Grains.Proof.step _ _ _ q80 (@Grains.Proof.head q41 q8 1000000 _ (@Grains.Proof.tail _ q41 64 _ q79)) 150 170 _ 20 _ _ (Grains.Proof.nil q8) rfl
                                            have q96 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q77 q78) (Grains.Proof.head _ _ _ _ q79) 5 0 _ 19999995 (RankCircuits.Cash.Proof.pre q8 150 RankCircuits.Cash.Proof.eps) q32 q95 rfl
                                            have q97 := Grains.Proof.step _ _ _ q77 q78 0 0 _ 1279999680 q85 q32 q96 rfl
                                            have q98 := Grains.Proof.step _ _ _ q76 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                              (Scale.grain P.s))))) 0 0 _ 40959989760 q85 q32 q97 rfl
                                            have q99 := Grains.Proof.step _ _ _ q75 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1310719672320 q85 q32 q98 rfl
                                            have q100 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q74 0 0 _ 1310719672320 q85 q32 q99 rfl
                                            have q101 := Grains.Proof.repay 1000000 1310719672320 13 q85 q32 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf
                                              ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q85)) (Grains.Proof.b_one 1000000 rfl) q100 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                            have q102 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                            have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                              (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q32) rfl
                                            have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                              (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q85) rfl
                                            have q105 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q32)
                                              (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85)
                                            have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                                            have q107 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q101 q102 q106
                                            have q108 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                            have q109 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q107 q108 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                            have q110 := Grains.Proof.lower _ _ _ q80 (@Grains.Proof.head q41 q8 1000000 _ (@Grains.Proof.tail _ q41 64 _ q79))
                                            have q111 := Grains.Proof.pre_pos _ 170 _ q110 Grains.Proof.eps_pos
                                            have q112 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q111 rfl
                                            have q113 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q32 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                              (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                            have q114 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
                                            have q115 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q113 q114
                                            have q116 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32))
                                              (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85)
                                            have q117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 q116
                                            have q118 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q109 q112 q117
                                            have q120 := fun (q1 : ¬q2 ≤ q4) => have q38 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                              have q54 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q37 q38) (RankCircuits.Cash.Proof.certify _ _ _ _ q52 q53)
                                              (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q50
                                              (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q94 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q54 q88
                                              (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q92 q93) :); have q119 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q94 q118
                                              (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                              (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ rfl) q34) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q85 _ _ rfl) q34) :); (RankCircuits.Cash.Proof.hfalse q119 :)
                                            exact Classical.byContradiction q120))
  have lo := h.peel a rich size (fun i => x.w.cold (a i) - (P.s.F : ℝ)⁻¹)
    (fun i _ c => sub_le_iff_le_add.mpr (s.calm (atom i) h.full c))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo
  have up := x.sound.cold_pi a (rich.has (by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1
                                              let q2 : ℝ := Nat.cast (Scale.T P.s)
                                              have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                              have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                              have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                              have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                              have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                              have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                                              have q11 := Grains.Proof.pre_pos _ 170 _ q10 Grains.Proof.eps_pos
                                              let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have q13 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                                              have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q13) rfl
                                              have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q14
                                              have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q13) rfl
                                              have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                              have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q13) rfl
                                              have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                              have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q13) rfl
                                              have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q20
                                              have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q13) rfl
                                              have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                              have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q13) rfl
                                              have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                              have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q13) rfl
                                              have q27 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q26
                                              have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q13) rfl
                                              have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                                              have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q13) rfl
                                              have q31 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q30
                                              have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q13) rfl
                                              have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                                              have q34 := RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q13
                                              have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                              have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q35
                                              have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q38 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Nat.cast (SlotList.size (Block.slots (Block.pi fun i => Block.map (Mask.play s.mask) (A i)))))
                                              have q39 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots (Block.pi fun i => Block.map
                                                (Mask.play s.mask) (A i))))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps))
                                              have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q38 (RankCircuits.Cash.Proof.normNeg _ _ _ q36 q37) q39
                                              have q42 := @RankCircuits.Cash.Rules.castNatPow ℝ q12 (Scale.T P.s) 170
                                              have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q13) rfl
                                              have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 4 _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2)
                                                (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 4 1 q13) rfl)) q43
                                              have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q13) rfl
                                              have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
                                              have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 1 q13) rfl
                                              have q48 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q47
                                              have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 21 21 q13) rfl
                                              have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
                                              have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 42 42 q13) rfl
                                              have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                              have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 84 1 q13) rfl
                                              have q54 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q53
                                              have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 85 85 q13) rfl
                                              have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
                                              have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots (Block.pi fun i => Block.map (Mask.play s.mask)
                                                (A i))))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q58 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 170 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Block.slots (Block.pi fun i => Block.map (Mask.play s.mask) (A i))))) 1 RankCircuits.Cash.Proof.eps))
                                              have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q42 q56) (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q57) q58
                                              have q60 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Block.slots (Block.pi a))) (Scale.T P.s ^ 170 :) size
                                              have q62 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q2 170 RankCircuits.Cash.Proof.eps)
                                              have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                                              have q64 := RankCircuits.Cash.Proof.preB q2 _ _ _ 170 130 q13
                                              have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q64 rfl
                                              have q66 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q63 q65 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                              have q68 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 130 _ 130 _ _ (Grains.Proof.nil q2) rfl
                                              let q69 := RankCircuits.Cash.Proof.pre q2 130 RankCircuits.Cash.Proof.eps
                                              have q70 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 130000000 RankCircuits.Cash.Proof.eps q69 q68 rfl
                                              have q71 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 8320000000 RankCircuits.Cash.Proof.eps q69 q70 rfl
                                              have q72 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                (Scale.grain P.s))))) 0 0 _ 266240000000 RankCircuits.Cash.Proof.eps q69 q71 rfl
                                              have q73 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                (Scale.grain P.s)))) 0 0 _ 8519680000000 RankCircuits.Cash.Proof.eps q69 q72 rfl
                                              have q74 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 8519680000000 RankCircuits.Cash.Proof.eps q69 q73 rfl
                                              have q75 := Grains.Proof.repay 1000000 8519680000000 13 RankCircuits.Cash.Proof.eps q69 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69))
                                                (Grains.Proof.b_one 1000000 rfl) q74 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                              have q76 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                              have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q13 rfl
                                              have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q69) rfl
                                              have q79 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q69)
                                              have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79
                                              have q81 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q75 q76 q80
                                              have q82 := Grains.Proof.pre_pos _ 130 _ q10 Grains.Proof.eps_pos
                                              have q83 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q82 rfl
                                              have q84 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q69 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                              have q85 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69)
                                              have q86 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q81 q83 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q84 q85)
                                              have q88 := fun (q1 : (¬Nat.cast (SlotList.size (Block.slots (Block.pi fun i => Block.map (Mask.play s.mask) (A i)))) ≤ q2 ^ 300 :)) =>
                                                have q41 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q61 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q41
                                                (RankCircuits.Cash.Proof.certify _ _ _ _ q59 q60) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) q57 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                                have q67 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q61 q66 :);
                                                have q87 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 q86 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q69 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q87 :)
                                              exact Classical.byContradiction q88)))

  unfold State.value
  rw [x.sound.cold_same e]
  change |x.w.cold (.pi a) - ∑ i, x.w.cold (a i)| ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := cold x.w (Block.pi a)
   let q3 := q2 - ∑ i, cold x.w (a i)
   let q4 := |q3|
   let q5 : ℝ := Nat.cast (Scale.T P.s)
   let q6 := q5 ^ 400
   let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q9 := |q3|
   have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (∑ x_1, cold x.w (a x_1))
   let q11 := RankCircuits.Cash.Proof.pre (∑ x_1, cold x.w (a x_1)) 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q13 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q12) (@RankCircuits.Cash.Proof.aj ℝ q8 q14 q15)
   let q17 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q18
   let q20 := RankCircuits.Cash.Proof.node q14 q15
   let q21 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q16 q19 (@RankCircuits.Cash.Proof.aj ℝ q8 q20 q21)
   have q24 := fun (q7 : q9 = q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q22 q7
   have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q28 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
   have q29 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q26 q27 q28
   let q30 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
   have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q16 q29) q19 (@RankCircuits.Cash.Proof.aj ℝ q8 q30 q21)
   have q33 := fun (q25 : q9 = -q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q31 q25
   have q34 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q3)
   let q36 := RankCircuits.Cash.Proof.pre q6⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q36) (@Eq.refl Bool true)
   have q38 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q6⁻¹)) q37
   have q39 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q8 1 q6) q38
   have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q39 q40
   have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q4) q41 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q44 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q44
   have q46 := Grains.Proof.lower _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q48 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q49 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q50 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49)
   have q51 := Grains.Proof.lower _ _ _ q50 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail _ _ 64 _ q49))
   have q52 := Grains.Proof.pre_pos _ 400 _ q51 Grains.Proof.eps_pos
   have q53 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q36 RankCircuits.Cash.Proof.eps q36 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q36)
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q53 (@Eq.refl Bool true)
   have q55 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q17 RankCircuits.Cash.Proof.eps q17 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q17)
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 (@Eq.refl Bool true)
   let q57 := RankCircuits.Cash.Proof.pre q5 400 q36
   have q58 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 400 q17))
   have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q56 q58
   have q61 := @RankCircuits.Cash.Proof.epsL ℝ q8 RankCircuits.Cash.Proof.eps
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q61) rfl
   have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q62
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 1 q61) rfl
   have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q64
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 3 3 q61) rfl
   have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q66
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 6 6 q61) rfl
   have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q68
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 12 12 q61) rfl
   have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q69 q70
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 24 1 q61) rfl
   have q73 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q72
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 25 25 q61) rfl
   have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q73 q74
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 50 50 q61) rfl
   have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q75 q76
   have q78 := RankCircuits.Cash.Proof.preB q5 _ _ _ 100 100 q61
   have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
   have q80 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q79
   have q81 := RankCircuits.Cash.Proof.preB q5 _ _ _ 200 200 q61
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
   have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q82
   have q84 := RankCircuits.Cash.Proof.preL q5 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q8 q36)
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
   let q86 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q87 := @RankCircuits.Cash.Proof.ajs ℝ q8 q86 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q88 := Grains.Proof.invert _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q6⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q52 rfl) q85 q87
   have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 rfl
   have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q57) (@Eq.refl Bool true)
   have q91 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q86
   have q92 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q86 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q86 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q86) q89 q90 q91
   have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q95 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q12 q28
   have q96 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.azl ℝ q8 q21)
   have q97 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q2 _ _ q30 q10 (@RankCircuits.Cash.Proof.normNeg ℝ _ q2 q14 _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) q26)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) up
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
   have q102 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := Grains.Proof.lower _ _ _ q51 (@Grains.Proof.head q5 _ 1000000 _ (@Grains.Proof.tail _ q5 1000000 _ (@Grains.Proof.tail _ _ 64 _ q49)))
   have q108 := Grains.Proof.pre_pos _ 1 _ q107 Grains.Proof.eps_pos
   let q109 : ℝ := Nat.cast (Scale.F P.s)
   let q110 := RankCircuits.Cash.Proof.pre q109 1 RankCircuits.Cash.Proof.eps
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q110) rfl
   have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q5 q17 q110 _ 400 (@RankCircuits.Cash.Proof.preR ℝ _ q109 q17 _ q17 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q17))) rfl
   let q113 := RankCircuits.Cash.Proof.pre q109 1 q17
   let q114 := RankCircuits.Cash.Proof.pre q5 400 q113
   have q115 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114)
   have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q112 q115
   let q118 : ℝ := Nat.cast (Fintype.card ι)
   let q119 := RankCircuits.Cash.Proof.pre q109⁻¹ 1 RankCircuits.Cash.Proof.eps
   have q120 := RankCircuits.Cash.Proof.preL q118 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q119)
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
   have q122 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q118) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q109⁻¹)) q121
   let q123 := RankCircuits.Cash.Proof.pre q118 1 q119
   have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 (RankCircuits.Cash.Proof.normNeg _ _ _ q122 q124) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q123) q15 (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q123) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q12 q126 q28
   have q128 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q125 q127) (@RankCircuits.Cash.Proof.right0 ℝ _ q15 _ q14 q20 _
     (@RankCircuits.Cash.Proof.aj ℝ q8 q14 q15) (@RankCircuits.Cash.Proof.aj ℝ _ q20 _))
   have q129 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q128 lo
   have q130 := RankCircuits.Cash.Proof.preR q109 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q13)
   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
   have q132 := RankCircuits.Cash.Proof.preR q109 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q11)
   have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q132 rfl
   let q134 := RankCircuits.Cash.Proof.pre q109 1 q13
   let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q134
   let q136 := RankCircuits.Cash.Proof.pre q109 1 q11
   let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q136
   have q138 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q133 (@RankCircuits.Cash.Proof.ajs ℝ q8 q135 q137)
   have q139 := @RankCircuits.Cash.Proof.preR ℝ _ q109 q123 RankCircuits.Cash.Proof.eps q123 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q123)
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 (@Eq.refl Bool true)
   have q141 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q137 q135) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q109 1 q123))
   have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q138 q140 q141
   have q143 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q129 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q108 rfl) q142
   let q144 := RankCircuits.Cash.Proof.pre q118 1 RankCircuits.Cash.Proof.eps
   have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q144) rfl
   have q146 := RankCircuits.Cash.Proof.preR q118 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q119)
   have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q109 _ _ _ 1 q146) (@Eq.refl Bool true)
   have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q145 q147 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q149 := RankCircuits.Cash.Proof.preL q109 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q8 q119)
   have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
   have q151 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q109 1 q119)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q152 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q109) (@RankCircuits.Cash.Proof.normAtom ℝ q8 (q109⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q108 rfl) q150 q151
   have q153 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q143 (RankCircuits.Cash.Proof.heqMul _ _ _ q152 q148) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left1 ℝ _ q137 q135 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q135 _) (@RankCircuits.Cash.Proof.aj ℝ _ q137 _)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q17) rfl
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q13) rfl
   have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q11) rfl
   have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@RankCircuits.Cash.Proof.aj ℝ q8 q14 q15)
   have q158 := @RankCircuits.Cash.Proof.aj ℝ q8 q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
   have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q157 q154 q158
   have q160 := RankCircuits.Cash.Proof.preR q109 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q17)
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q160 rfl
   have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q130 rfl
   have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q132 rfl
   let q164 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q134
   let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136
   have q166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@RankCircuits.Cash.Proof.ajs ℝ q8 q164 q165)
   let q167 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113
   have q168 := @RankCircuits.Cash.Proof.ajs ℝ q8 (RankCircuits.Cash.Proof.node q165 q164) q167
   have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q161 q168
   have q171 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q173 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q144
   have q174 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q172 (@RankCircuits.Cash.Proof.azl ℝ q8 q173)
   have q175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q171 q174 (@RankCircuits.Cash.Proof.azl ℝ q8 q173)
   have q176 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.aj ℝ q8 q167 q173)
   have q178 := @RankCircuits.Cash.Proof.preR ℝ _ q5 q113 RankCircuits.Cash.Proof.eps q113 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q113)
   have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q178 (@Eq.refl Bool true)
   have q180 := RankCircuits.Cash.Proof.preR q5 _ _ _ 400 (@RankCircuits.Cash.Proof.epsR ℝ q8 q144)
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
   let q182 := RankCircuits.Cash.Proof.pre q5 400 q144
   have q183 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182)
   have q184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q179 q181 q183
   have q187 := @RankCircuits.Cash.Rules.castNatPow ℝ q8 (Scale.T P.s) 150
   have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 4 q61) rfl
   have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q61) rfl
   have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q189
   have q191 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q190 q188
   have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 8 1 q61) rfl
   have q193 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q191 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q192
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 9 9 q61) rfl
   have q195 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q194
   have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 18 18 q61) rfl
   have q197 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q195 q196
   have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 36 1 q61) rfl
   have q199 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q197 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q198
   have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 37 37 q61) rfl
   have q201 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q199 q200
   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 74 1 q61) rfl
   have q203 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.normAtom ℝ q8 q5) q202
   have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 75 75 q61) rfl
   have q205 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q203 q204
   have q206 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q207 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q118) q206
   have q208 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 150 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q144)
   have q209 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q187 q205) q207 q208
   have q210 := @RankCircuits.Cash.Proof.sendCmp ℝ q8 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Fintype.card ι) (Scale.T P.s ^ 150 :) card
   have q211 := RankCircuits.Cash.Proof.certify _ _ _ _ q209 q210
   have q212 := RankCircuits.Cash.Proof.preB q5 _ _ _ 150 400 q61
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q212 rfl
   have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q180 rfl
   let q215 := RankCircuits.Cash.Proof.pre q5 550 RankCircuits.Cash.Proof.eps
   have q216 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182)
   have q217 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q214 q216
   have q218 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q211 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q52 rfl) q217
   have q220 := Grains.Proof.step _ _ _ q51 (@Grains.Proof.head q5 q109 1000000 _ (@Grains.Proof.tail _ q5 1000000 _ (@Grains.Proof.tail _ _ 64 _ q49))) 0 1 _ 1 _ _ (Grains.Proof.nil q109) rfl
   have q221 := Grains.Proof.step _ _ _ q50 (@Grains.Proof.head _ q5 1000000 _ (@Grains.Proof.tail _ _ 64 _ q49)) 550 0 _ 999450 RankCircuits.Cash.Proof.eps q110 q220 rfl
   have q222 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49) 0 0 _ 999450000000 q215 q110 q221 rfl
   have q223 := Grains.Proof.step _ _ _ q47 q48 0 0 _ 63964800000000 q215 q110 q222 rfl
   have q224 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2046873600000000 q215 q110 q223 rfl
   have q225 := Grains.Proof.step _ _ _ q45 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65499955200000000 q215 q110 q224 rfl
   have q226 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q44 0 0 _ 65499955200000000 q215 q110 q225 rfl
   let q227 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q110
   have q228 := Grains.Proof.repay 1000000 65499955200000000 13 q215 q110 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q215) q227)
     (Grains.Proof.b_one 1000000 rfl) q226 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q229 := @RankCircuits.Cash.Proof.hpos ℝ q8 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q215) rfl
   have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q8 q110) rfl
   let q232 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215
   have q233 := @RankCircuits.Cash.Proof.aj ℝ q8 q232 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q110)
   have q234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q230 q231 q233
   have q235 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q228 q229 q234
   have q236 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q108 rfl
   have q237 := @RankCircuits.Cash.Proof.aLeaf ℝ q8 q110 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q238 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q237 (@RankCircuits.Cash.Proof.aj ℝ q8 q232 q227)
   have q239 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q235 q236 q238
   have q243 := fun (q1 : ¬q4 ≤ 1 / q6) => have q43 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 (@RankCircuits.Cash.Proof.negLE ℝ _ q4 _ q1) :); have q60 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q43
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q52 rfl) q59 :); have q93 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q60 (RankCircuits.Cash.Proof.heqMul _ _ _ q88 q92) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q86 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q57 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q105 := (fun
     (q35 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q20 q21)) => have q98 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q97 q35 q96 :);
     have q100 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q98 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q52 rfl) q99 :);
     have q101 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q93 q100 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q104 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q101 q102 q103 :); (RankCircuits.Cash.Proof.hfalse q104 :) :);
     have q117 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q93 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q108 rfl) q116 :); have q241 := (fun (q106 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
     (RankCircuits.Cash.Proof.node q30 q21)) => have q170 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q106 q159) q169 :);
     have q177 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q153 q170 q176 :); have q185 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q177 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q52 rfl) q184 :); have q186 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q117 q185 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q114 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     have q219 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q186 q218 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q182 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q240 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q219 q239 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q232 q227 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q215 _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q110 _ _ (@Eq.refl Bool true)) q28) :); (RankCircuits.Cash.Proof.hfalse q240 :) :); (Or.elim (Or.imp q24 q33 (And.right (And.right q34))) q105 q241 :)
   exact Classical.byContradiction q243)

end Near

end Seal

end OAI.NumberTheory.EllipticRank.Inv.Palette
