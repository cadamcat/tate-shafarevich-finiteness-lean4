-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Hold
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

/-- One execution walk; alt used only for projection comparisons. -/
structure Act (s : Seal W B) (x : State W) (p : P.Op) (a : Bundle P.W p.shape)
    (y z : State W) (t : P.Stamp) : Prop where
  free : x.Free a
  walk : x.Walk a.slots y
  alt : s.Near z
  exe : x.w.Execution a p.b p.k p.i y.w z.w t

variable {p : P.Op} {a : Bundle P.W p.shape}

/-- Execute instruction on actual input. Reference ports available jointly
with actual and dormant holdings. Both main and alternative move lift to walks
leaving dormant alone; alternative endpoint Near. -/
theorem act (close : s.base.Below ((P.s.T : ℝ)^100) x) (f : x.Free a)
    (b : s.Frame p.b) (r : s.Frame p.result) (v : p.shape.vol ≤ P.s.H / 4) :
    ∃ y z t, s.Act x p a y z t := by
  have n : s.Near x := close.mono (by (set_option backward.isDefEq.respectTransparency false in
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
                                       have q46 := Grains.Proof.repay 1000000 6553600000000 13 RankCircuits.Cash.Proof.eps q34 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                         ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34))
                                         (Grains.Proof.b_one 1000000 rfl) q45 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q47 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                       have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q13 rfl
                                       have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                         (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q34) rfl
                                       have q50 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                         ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)
                                       have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q50
                                       have q52 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q46 q47 q51
                                       have q53 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q11 rfl
                                       have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q34 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                         (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                       have q55 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
                                       have q56 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q52 q53 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q54 q55)
                                       have q58 := fun (q1 : (¬q2 ^ 100 ≤ q2 ^ 200 :)) => have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                         have q39 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q33 q38 :); have q57 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q56
                                         (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                         (RankCircuits.Cash.Proof.hfalse q57 :)
                                       exact Classical.byContradiction q58))
  have all := ((r.rich n).prod (b.rich n)).combine f.has
    (f.special.prod x.owned.special)
    (by rw [SlotList.size_prod]; (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := SlotList.size (Bundle.slots (Op.result p))
                                  let q3 := SlotList.size (Bundle.slots p.b)
                                  let q4 : ℝ := Nat.cast (Scale.T P.s)
                                  have q5 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                  have q6 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q5
                                  have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                  have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q9 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q10 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10)
                                  have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10))
                                  have q13 := Grains.Proof.pre_pos _ 40 _ q12 Grains.Proof.eps_pos
                                  let q14 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q15 := @RankCircuits.Cash.Proof.epsL ℝ q14 RankCircuits.Cash.Proof.eps
                                  have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q15) rfl
                                  have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q16
                                  have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q15) rfl
                                  have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                  have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q15) rfl
                                  have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                  have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q15) rfl
                                  have q23 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q21 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q22
                                  have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q15) rfl
                                  have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                  have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 18 q15) rfl
                                  have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                  have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 36 1 q15) rfl
                                  have q29 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q27 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q28
                                  have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 37 37 q15) rfl
                                  have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
                                  have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 74 1 q15) rfl
                                  have q33 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) q32
                                  have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 75 75 q15) rfl
                                  have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q34
                                  have q36 := RankCircuits.Cash.Proof.preB q4 _ _ _ 150 150 q15
                                  have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                  have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q37
                                  have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 (RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q40 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q14 q2 q3) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                  let q41 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
                                  let q42 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                                  let q43 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 300 RankCircuits.Cash.Proof.eps)
                                  let q44 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q3) 1 RankCircuits.Cash.Proof.eps
                                  have q45 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.node q43 q42) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
                                  have q46 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q14 q42 q43) q45
                                  have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q40 (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q39) q46
                                  have q49 := @RankCircuits.Cash.Rules.castNatPow ℝ q14 (Scale.T P.s) 40
                                  have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 5 5 q15) rfl
                                  have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q4 4 _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q14 q4) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.preB ℝ _ q4 _ _ _ 4 1 q15) rfl)) q50
                                  have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 10 10 q15) rfl
                                  have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
                                  have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 20 20 q15) rfl
                                  have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q53 q54
                                  have q56 := @RankCircuits.Cash.Proof.normAtom ℝ q14 (Nat.cast q2)
                                  have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q58 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q2) q42 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41) q56 q57
                                  let q59 := RankCircuits.Cash.Proof.pre q4 40 RankCircuits.Cash.Proof.eps
                                  let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                  have q61 := @RankCircuits.Cash.Proof.aj ℝ q14 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                                  have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q49 q55) q58 q61
                                  have q63 := @RankCircuits.Cash.Proof.sendCmp ℝ q14 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (Scale.T P.s ^ 40 :) (Frame.size r)
                                  have q65 := @RankCircuits.Cash.Proof.sendCmp ℝ q14 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 (Scale.T P.s ^ 40 :) (Frame.size b)
                                  have q66 := @RankCircuits.Cash.Proof.normAtom ℝ q14 (Nat.cast q3)
                                  have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q14 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q68 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q3) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44) q66 q67
                                  have q69 := @RankCircuits.Cash.Proof.aj ℝ q14 q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                  have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q49 q55) q68 q69
                                  have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q59 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                  let q72 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q59
                                  have q73 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.aj ℝ q14 q72 q43)
                                  have q74 := @RankCircuits.Cash.Proof.azr ℝ q14 (RankCircuits.Cash.Proof.node q72 q43)
                                  have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q73 q67 q74
                                  have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q59) rfl
                                  have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 40 260 q15) rfl
                                  have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q77 q78 (@RankCircuits.Cash.Proof.aj ℝ q14 q72 q43)
                                  have q81 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q10)) 0 260 _ 260 _ _ (Grains.Proof.nil q4) rfl
                                  let q82 := RankCircuits.Cash.Proof.pre q4 260 RankCircuits.Cash.Proof.eps
                                  have q83 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q8 q9) (Grains.Proof.head _ _ _ _ q10) 0 0 _ 260000000 RankCircuits.Cash.Proof.eps q82 q81 rfl
                                  have q84 := Grains.Proof.step _ _ _ q8 q9 0 0 _ 16640000000 RankCircuits.Cash.Proof.eps q82 q83 rfl
                                  have q85 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                    (Scale.grain P.s))))) 0 0 _ 532480000000 RankCircuits.Cash.Proof.eps q82 q84 rfl
                                  have q86 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 17039360000000 RankCircuits.Cash.Proof.eps q82 q85 rfl
                                  have q87 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q5 0 0 _ 17039360000000 RankCircuits.Cash.Proof.eps q82 q86 rfl
                                  let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                                  have q89 := Grains.Proof.repay 1000000 17039360000000 13 RankCircuits.Cash.Proof.eps q82 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                    ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q88) (Grains.Proof.b_one 1000000 rfl) q87 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have q90 := @RankCircuits.Cash.Proof.hpos ℝ q14 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                  have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                    (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) q15 rfl
                                  have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                    (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q14 q82) rfl
                                  have q93 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                    ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q82)
                                  have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93
                                  have q95 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q89 q90 q94
                                  have q96 := Grains.Proof.pre_pos _ 260 _ q12 Grains.Proof.eps_pos
                                  have q97 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q96 rfl
                                  have q98 := @RankCircuits.Cash.Proof.aj ℝ q14 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q88
                                  have q99 := @RankCircuits.Cash.Proof.aLeaf ℝ q14 q82 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                    (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                  have q100 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q95 q97 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q99 q98)
                                  have q102 := fun (q1 : (¬Nat.cast (q2 + q3) ≤ q4 ^ 300 :)) => have q48 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                    have q64 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q48 (RankCircuits.Cash.Proof.certify _ _ _ _ q62 q63) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.both ℝ _ q43 q42 q60 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q43 q60) q57 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                    have q76 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 (RankCircuits.Cash.Proof.certify _ _ _ _ q70 q65) q75 :);
                                    have q80 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q76 q79 :);
                                    have q101 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 q100 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q88 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ q82 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q101 :)
                                  exact Classical.byContradiction q102))
  have use : x.w.Has ((a.slots.prod p.result.slots).prod (x.bill.target.slots.prod p.b.slots)) :=
    all.of_bag (by simp only [SlotList.bag_prod]; ac_rfl)
  have re : x.w.Has (((a.slots.prod p.result.slots).prod x.bill.target.slots).prod p.b.slots) :=
    use.of_bag (by simp only [SlotList.bag_prod,add_assoc])

  have go : x.w.Has ((a.prod p.result).slots.prod p.b.slots) :=
    re.sub (by
      rw [Bundle.slots_prod]
      simp only [SlotList.bag_prod]
      exact add_le_add le_self_add le_rfl)
  obtain ⟨w,w',t,good,good',e⟩ := W.execute x.good a p.b p.k p.i v go
  obtain ⟨y,rfl,h⟩ := n.safe.walk good e.move f.has (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := Scale.H P.s
                                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                         have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (SlotList.size (Bundle.slots a)))
                                                         have q6 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                         have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q6 rfl
                                                         have q8 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q7
                                                         let q9 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                         have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q9) rfl
                                                         have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q8 q10
                                                         have q12 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 q2 2) q11
                                                         have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                         have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q5 (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q13) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have q16 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.T P.s) 40
                                                         let q17 : ℝ := Nat.cast (Scale.T P.s)
                                                         have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 2 2 q6) rfl
                                                         have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _
                                                           (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q6) rfl)) q18
                                                         have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 4 1 q6) rfl
                                                         have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q17) q20
                                                         have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 5 5 q6) rfl
                                                         have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                                         have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 10 10 q6) rfl
                                                         have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                                         have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q17 _ _ _ 20 20 q6) rfl
                                                         have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                                         have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Bundle.slots a))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         let q29 := RankCircuits.Cash.Proof.pre q17 40 RankCircuits.Cash.Proof.eps
                                                         have q30 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size
                                                           (Bundle.slots a))) 1 RankCircuits.Cash.Proof.eps))
                                                         have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q16 q27) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q28) q30
                                                         have q32 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Bundle.slots a)) (Scale.T P.s ^ 40 :)
                                                           (State.Free.size f)
                                                         have q34 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                         have q35 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q34
                                                         have q36 := Grains.Proof.lower _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                         have q37 := Grains.Proof.lower _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q38 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q39 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                         have q40 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q37 q38) (Grains.Proof.head _ _ _ _ q39)
                                                         have q41 := Grains.Proof.lower _ _ _ q40 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q39))
                                                         have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q39)))
                                                         have q43 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q39)))
                                                         have q44 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q39)))
                                                         have q45 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q42 q43) (Grains.Proof.head _ _ _ _ q44) 0 1 _ 1 _ _ (Grains.Proof.nil q2) rfl
                                                         have q46 := Grains.Proof.step _ _ _ q42 q43 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q9 q45 rfl
                                                         have q47 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head q17 _ 1000000 _ (@Grains.Proof.tail _ q17 1000000 _
                                                           (@Grains.Proof.tail _ _ 64 _ q39))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q9 q46 rfl
                                                         have q48 := Grains.Proof.step _ _ _ q40 (@Grains.Proof.head _ q17 1000000 _ (@Grains.Proof.tail _ _ 64 _ q39)) 40 0 _ 999999999999999960 RankCircuits.Cash.Proof.eps q9 q47 rfl
                                                         have q49 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q37 q38) (Grains.Proof.head _ _ _ _ q39) 0 0 _ 999999999999999960000000 q29 q9 q48 rfl
                                                         have q50 := Grains.Proof.step _ _ _ q37 q38 0 0 _ 63999999999999997440000000 q29 q9 q49 rfl
                                                         have q51 := Grains.Proof.step _ _ _ q36 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s))))) 0 0 _ 2047999999999999918080000000 q29 q9 q50 rfl
                                                         have q52 := Grains.Proof.step _ _ _ q35 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                           (Scale.grain P.s)))) 0 0 _ 65535999999999997378560000000 q29 q9 q51 rfl
                                                         have q53 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                           (@Scale.grain _))) 0 0 _ 65535999999999997378560000000 q29 q9 q52 rfl
                                                         have q54 := Grains.Proof.repay 1000000 65535999999999997378560000000 13 q29 q9 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q29) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) (Grains.Proof.b_one 1000000 rfl) q53 rfl
                                                           (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have q55 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                         have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q29) rfl
                                                         have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q9) rfl
                                                         have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (RankCircuits.Cash.Proof.leaf
                                                           ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q9)
                                                         have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q58
                                                         have q60 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q54 q55 q59
                                                         have q61 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q42 q43) (Grains.Proof.head _ _ _ _ q44)
                                                         have q62 := Grains.Proof.pre_pos _ 1 _ q61 Grains.Proof.eps_pos
                                                         have q63 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q62 rfl
                                                         have q64 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q9 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                           (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
                                                         have q65 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q9)
                                                         have q66 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q60 q63 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q64 q65)
                                                         have q68 := fun (q1 : ¬Nat.cast (SlotList.size (Bundle.slots a)) ≤ q2 / 2) => have q15 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q14
                                                           (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q33 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q15 (RankCircuits.Cash.Proof.certify _ _ _ _ q31 q32)
                                                           (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                           have q67 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q66 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q29 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q67 :)
                                                         exact Classical.byContradiction q68))
  have size : (a.slots.prod (p.k.prod p.i).slots).size ≤ P.s.T^41 := by
    change (a.slots.prod p.result.slots).size ≤ _
    rw [SlotList.size_prod]; (set_option backward.isDefEq.respectTransparency false in
                              let q2 := SlotList.size (Bundle.slots a)
                              let q3 := SlotList.size (Bundle.slots (Op.result p))
                              let q4 := Scale.T P.s
                              let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                              let q7 : ℝ := Nat.cast q4
                              have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                              have q9 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q8
                              have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 2 q6) rfl
                              have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 4 1 q6) rfl
                              have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q9 q10) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q11
                              have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 5 5 q6) rfl
                              have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                              have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 10 10 q6) rfl
                              have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                              have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 20 20 q6) rfl
                              have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                              have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 40 1 q6) rfl
                              have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q19
                              have q21 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q4 41) q20
                              have q22 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q21 (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                              have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q24 := RankCircuits.Cash.Proof.pre q7 41 RankCircuits.Cash.Proof.eps
                              have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q26 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                              have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q25 q26
                              have q28 := RankCircuits.Cash.Proof.normNeg ((RankCircuits.Cash.Proof.node (Nat.cast (q4 ^ 41)) RankCircuits.Cash.Proof.eps : ℝ) :) _ _ q22 q27
                              have q29 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q5 q2 q3) (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              let q30 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
                              let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                              let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                              let q33 := RankCircuits.Cash.Proof.node q32 q31
                              have q34 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q33
                              have q35 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q31 q32) q34
                              let q36 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q3) 1 RankCircuits.Cash.Proof.eps
                              let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                              have q38 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q33) q37
                              have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q29 q28 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q35 q38)
                              have q41 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (q4 ^ 40 :) (State.Free.size f)
                              have q42 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q4 40) q18
                              have q43 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q2)
                              have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q45 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q2) q31 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30) q43 q44
                              let q46 := RankCircuits.Cash.Proof.pre q7 40 RankCircuits.Cash.Proof.eps
                              let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                              have q48 := @RankCircuits.Cash.Proof.aj ℝ q5 q47 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                              have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 q45 q48
                              have q50 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q47
                              have q51 := @RankCircuits.Cash.Proof.left1 ℝ _ q32 q31 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30) RankCircuits.Cash.Proof.z q32 q44 (@RankCircuits.Cash.Proof.azr ℝ q5 q32)
                              let q52 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q47
                              have q53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@RankCircuits.Cash.Proof.aj ℝ q5 q52 q32)
                              have q54 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q52 q32) q37
                              have q56 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q3 (q4 ^ 40 :) (Frame.size r)
                              have q57 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast q3)
                              have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q59 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast q3) q37 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q57 q58
                              have q60 := @RankCircuits.Cash.Proof.aj ℝ q5 q47 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                              have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 q59 q60
                              have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q46 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              let q63 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q46
                              have q64 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q63
                              let q65 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q63
                              have q66 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q62 q64) (@RankCircuits.Cash.Proof.aj ℝ q5 q65 q32)
                              have q67 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.node q65 q32)
                              have q68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q66 q58 q67
                              have q70 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                              have q71 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q70
                              have q72 := Grains.Proof.lower _ _ _ q71 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                              have q73 := Grains.Proof.lower _ _ _ q72 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q74 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q75 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q76 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q73 q74) (Grains.Proof.head _ _ _ _ q75)
                              have q77 := Grains.Proof.step _ _ _ q76 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q75)) 40 41 _ 1 _ _ (Grains.Proof.nil q7) rfl
                              have q78 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q73 q74) (Grains.Proof.head _ _ _ _ q75) 0 0 _ 1000000 q46 q24 q77 rfl
                              have q79 := Grains.Proof.step _ _ _ q73 q74 0 0 _ 64000000 q46 q24 q78 rfl
                              have q80 := Grains.Proof.step _ _ _ q72 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2048000000 q46 q24 q79 rfl
                              have q81 := Grains.Proof.step _ _ _ q71 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65536000000 q46 q24 q80 rfl
                              have q82 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65536000000 q46 q24 q81 rfl
                              let q83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                              have q84 := Grains.Proof.repay 1000000 65536000000 13 q46 q24 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q46) q83) (Grains.Proof.b_one 1000000 rfl) q82 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              have q85 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                              have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q46) rfl
                              have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q24) rfl
                              let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q46
                              have q89 := @RankCircuits.Cash.Proof.aj ℝ q5 q88 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q24)
                              have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q87 q89
                              have q91 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q84 q85 q90
                              have q92 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                              have q93 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q91 q92 (@RankCircuits.Cash.Proof.left0 ℝ _ q88 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q88 _)
                                (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              have q94 := Grains.Proof.lower _ _ _ q76 (@Grains.Proof.head _ q7 1000000 _ (@Grains.Proof.tail _ _ 64 _ q75))
                              have q95 := Grains.Proof.pre_pos _ 41 _ q94 Grains.Proof.eps_pos
                              have q96 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q95 rfl
                              have q97 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q24 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                              have q98 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q88) q83
                              have q99 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q93 q96 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q97 q98)
                              have q101 := fun (q1 : (¬q2 + q3 ≤ q4 ^ 41 :)) => have q40 := (RankCircuits.Cash.Proof.certify _ _ _ _ q39 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ rfl (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :);
                                have q55 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q40 (RankCircuits.Cash.Proof.certify _ _ _ _ q49 q41) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q53 q54) :);
                                have q69 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q55 (RankCircuits.Cash.Proof.certify _ _ _ _ q61 q56) q68 :);
                                have q100 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q69 q99 (@RankCircuits.Cash.Proof.both ℝ _ q65 q32 _ q83 _ _ _
                                (@RankCircuits.Cash.Proof.both ℝ _ _ q63 _ q88 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ rfl) q26)
                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q24 _ _ rfl) q26) :); (RankCircuits.Cash.Proof.hfalse q100 :)
                              exact Classical.byContradiction q101)
  obtain ⟨z,rfl,j⟩ := n.safe.walk good' e.second re.left (by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := Scale.H P.s
                                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                              have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                              have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q5 rfl
                                                              have q7 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q6
                                                              let q8 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                              have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                                              have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q7 q9
                                                              have q11 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 q2 2) q10
                                                              have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                              have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots (Bundle.prod p.k p.i)))))
                                                              have q14 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a)
                                                                (Bundle.slots (Bundle.prod p.k p.i))))) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8)
                                                              have q15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q12) q14
                                                              have q17 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.T P.s) 41
                                                              let q18 : ℝ := Nat.cast (Scale.T P.s)
                                                              have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 2 2 q5) rfl
                                                              have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _
                                                                (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q5) rfl)) q19
                                                              have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 4 1 q5) rfl
                                                              have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q18) q21
                                                              have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 5 5 q5) rfl
                                                              have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                              have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 10 10 q5) rfl
                                                              have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                                                              have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 20 20 q5) rfl
                                                              have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                                                              have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q18 _ _ _ 40 1 q5) rfl
                                                              have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q18) q29
                                                              have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots
                                                                (Bundle.prod p.k p.i))))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              let q32 := RankCircuits.Cash.Proof.pre q18 41 RankCircuits.Cash.Proof.eps
                                                              have q33 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                                                (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots (Bundle.prod p.k p.i))))) 1 RankCircuits.Cash.Proof.eps))
                                                              have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q17 q30) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q31) q33
                                                              have q35 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (SlotList.prod (Bundle.slots a)
                                                                (Bundle.slots (Bundle.prod p.k p.i)))) (Scale.T P.s ^ 41 :) size
                                                              have q37 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                              have q38 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q37
                                                              have q39 := Grains.Proof.lower _ _ _ q38 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                              have q40 := Grains.Proof.lower _ _ _ q39 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                              have q41 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                              have q42 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                              have q43 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q40 q41) (Grains.Proof.head _ _ _ _ q42)
                                                              have q44 := Grains.Proof.lower _ _ _ q43 (@Grains.Proof.head _ q18 1000000 _ (@Grains.Proof.tail _ _ 64 _ q42))
                                                              have q45 := Grains.Proof.lower _ _ _ q44 (@Grains.Proof.head q18 _ 1000000 _ (@Grains.Proof.tail _ q18 1000000 _ (@Grains.Proof.tail _ _ 64 _ q42)))
                                                              have q46 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q18 _ 1000000 _ (@Grains.Proof.tail _ q18 1000000 _ (@Grains.Proof.tail _ _ 64 _ q42)))
                                                              have q47 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q18 _ 1000000 _ (@Grains.Proof.tail _ q18 1000000 _ (@Grains.Proof.tail _ _ 64 _ q42)))
                                                              have q48 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q45 q46) (Grains.Proof.head _ _ _ _ q47) 0 1 _ 1 _ _ (Grains.Proof.nil q2) rfl
                                                              have q49 := Grains.Proof.step _ _ _ q45 q46 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q8 q48 rfl
                                                              have q50 := Grains.Proof.step _ _ _ q44 (@Grains.Proof.head q18 _ 1000000 _ (@Grains.Proof.tail _ q18 1000000 _
                                                                (@Grains.Proof.tail _ _ 64 _ q42))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q8 q49 rfl
                                                              have q51 := Grains.Proof.step _ _ _ q43 (@Grains.Proof.head _ q18 1000000 _ (@Grains.Proof.tail _ _ 64 _ q42)) 41 0 _ 999999999999999959 RankCircuits.Cash.Proof.eps q8 q50 rfl
                                                              have q52 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q40 q41) (Grains.Proof.head _ _ _ _ q42) 0 0 _ 999999999999999959000000 q32 q8 q51 rfl
                                                              have q53 := Grains.Proof.step _ _ _ q40 q41 0 0 _ 63999999999999997376000000 q32 q8 q52 rfl
                                                              have q54 := Grains.Proof.step _ _ _ q39 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                (Scale.grain P.s))))) 0 0 _ 2047999999999999916032000000 q32 q8 q53 rfl
                                                              have q55 := Grains.Proof.step _ _ _ q38 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                (Scale.grain P.s)))) 0 0 _ 65535999999999997313024000000 q32 q8 q54 rfl
                                                              have q56 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                (@Scale.grain _))) 0 0 _ 65535999999999997313024000000 q32 q8 q55 rfl
                                                              have q57 := Grains.Proof.repay 1000000 65535999999999997313024000000 13 q32 q8 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8))
                                                                (Grains.Proof.b_one 1000000 rfl) q56 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                              have q58 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                              have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q32) rfl
                                                              have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                                              have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (RankCircuits.Cash.Proof.leaf
                                                                ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q8)
                                                              have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q61
                                                              have q63 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q57 q58 q62
                                                              have q64 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q45 q46) (Grains.Proof.head _ _ _ _ q47)
                                                              have q65 := Grains.Proof.pre_pos _ 1 _ q64 Grains.Proof.eps_pos
                                                              have q66 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q65 rfl
                                                              have q67 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                (⟨1, 0, 1⟩) rfl
                                                              have q68 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q8)
                                                              have q69 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q63 q66 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q67 q68)
                                                              have q71 := fun (q1 : ¬Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots (Bundle.prod p.k p.i)))) ≤ q2 / 2) =>
                                                                have q16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q15 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                have q36 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q16 (RankCircuits.Cash.Proof.certify _ _ _ _ q34 q35) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                                have q70 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q69 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                (@RankCircuits.Cash.Proof.cLeaf ℝ _ q32 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                (RankCircuits.Cash.Proof.hfalse q70 :)
                                                              exact Classical.byContradiction q71))
  have below := j.below (d := (P.s.T : ℝ)^45) (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 : ℝ := Nat.cast P.s.M
                                                   let q3 : ℝ := Nat.cast (Scale.T P.s)
                                                   have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                   have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                                                   have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                   have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                   have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                   have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                   have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
                                                   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 64 _ q9))
                                                   have q12 := Grains.Proof.pre_pos _ 41 _ q11 Grains.Proof.eps_pos
                                                   let q13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   have q14 := @RankCircuits.Cash.Proof.epsL ℝ q13 RankCircuits.Cash.Proof.eps
                                                   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q14) rfl
                                                   have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q15
                                                   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q14) rfl
                                                   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                                   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q14) rfl
                                                   have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q19
                                                   have q21 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots (Bundle.prod p.k p.i)))))
                                                   have q22 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots
                                                     (Bundle.prod p.k p.i))))) 1 RankCircuits.Cash.Proof.eps)
                                                   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q22) (@Eq.refl Bool true)
                                                   have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q21 q20 q23
                                                   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q14) rfl
                                                   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q14) rfl
                                                   have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q26
                                                   have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q25
                                                   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q14) rfl
                                                   have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q29
                                                   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q14) rfl
                                                   have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
                                                   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 1 q14) rfl
                                                   have q34 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q33
                                                   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 11 11 q14) rfl
                                                   have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
                                                   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 22 22 q14) rfl
                                                   have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
                                                   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 44 1 q14) rfl
                                                   have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q39
                                                   have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre q3 45 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q41) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                   have q44 := @RankCircuits.Cash.Rules.castNatPow ℝ q13 (Scale.T P.s) 41
                                                   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 20 q14) rfl
                                                   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q14) rfl
                                                   have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q46
                                                   have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q45
                                                   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 40 1 q14) rfl
                                                   have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q49
                                                   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots
                                                     (Bundle.prod p.k p.i))))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q52 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 41 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots (Bundle.prod p.k p.i))))) 1 RankCircuits.Cash.Proof.eps))
                                                   have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q44 q50) (RankCircuits.Cash.Proof.normNeg _ _ _ q21 q51) q52
                                                   have q54 := @RankCircuits.Cash.Proof.sendCmp ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots
                                                     (Bundle.prod p.k p.i)))) (Scale.T P.s ^ 41 :) size
                                                   have q55 := Grains.Proof.pre_pos _ 5 _ q10 Grains.Proof.eps_pos
                                                   have q56 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre q3 41 RankCircuits.Cash.Proof.eps)
                                                   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q56) rfl
                                                   have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q22) rfl
                                                   have q59 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre q3 41 RankCircuits.Cash.Proof.eps)))
                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots
                                                     (Bundle.prod p.k p.i))))) 1 RankCircuits.Cash.Proof.eps)))
                                                   have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q58 q59
                                                   have q61 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q53 q54) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q55 rfl) q60
                                                   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 41 4 q14) rfl
                                                   have q64 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q63 q57 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                   have q66 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 64 _ q9)) 0 4 _ 4 _ _ (Grains.Proof.nil q3) rfl
                                                   let q67 := RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps
                                                   have q68 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 5 0 _ 3999995 RankCircuits.Cash.Proof.eps q67 q66 rfl
                                                   let q69 := RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps
                                                   have q70 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 255999680 q69 q67 q68 rfl
                                                   have q71 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                     (Scale.grain P.s))))) 0 0 _ 8191989760 q69 q67 q70 rfl
                                                   have q72 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262143672320 q69 q67 q71 rfl
                                                   have q73 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 262143672320 q69 q67 q72 rfl
                                                   have q74 := Grains.Proof.repay 1000000 262143672320 13 q69 q67 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q69)) (Grains.Proof.b_one 1000000 rfl) q73 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                   have q75 := @RankCircuits.Cash.Proof.hpos ℝ q13 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q67) rfl
                                                   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q69) rfl
                                                   have q78 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q67)
                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
                                                   have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q78
                                                   have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q74 q75 q79
                                                   have q81 := Grains.Proof.pre_pos _ 4 _ q11 Grains.Proof.eps_pos
                                                   have q82 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q81 rfl
                                                   have q83 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q67 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                   have q84 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
                                                   have q85 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q80 q82 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q83 q84)
                                                   have q87 := fun (q1 : (¬Nat.cast (SlotList.size (SlotList.prod (Bundle.slots a) (Bundle.slots (Bundle.prod p.k p.i)))) * q2 ^ 5 ≤ q3 ^ 45 :)) =>
                                                     have q43 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                     have q62 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 q61 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                     have q65 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q12 rfl) q62 q64 :);
                                                     have q86 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 q85 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q67 _ _
                                                     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q69 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q86 :)
                                                   exact Classical.byContradiction q87))
  exact ⟨y,z,t,f,h,(close.trans below).mono (by (set_option backward.isDefEq.respectTransparency false in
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
                                                 have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q13) rfl
                                                 have q31 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 2 _ _ q15 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                   (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 2 q13) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q30
                                                 have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q13) rfl
                                                 have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                                                 have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 1 q13) rfl
                                                 have q35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q33 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q34
                                                 have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 11 11 q13) rfl
                                                 have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
                                                 have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 22 22 q13) rfl
                                                 have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q38
                                                 have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 44 1 q13) rfl
                                                 have q41 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q40
                                                 have q42 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q29 q41 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 200 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q44 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 100 _ _ q29 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                   (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 100 100 q13) rfl)) q43
                                                 have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 q44 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                 have q47 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q2 45 RankCircuits.Cash.Proof.eps)
                                                 have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                                 have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 45 155 q13) rfl
                                                 have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 45 55 q13) rfl
                                                 have q51 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q49 q50 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q52 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 45 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 200 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                   (RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps)))
                                                 have q53 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q48 q51 q52
                                                 have q55 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 55 155 _ 100 _ _ (Grains.Proof.nil q2) rfl
                                                 let q56 := RankCircuits.Cash.Proof.pre q2 55 RankCircuits.Cash.Proof.eps
                                                 let q57 := RankCircuits.Cash.Proof.pre q2 155 RankCircuits.Cash.Proof.eps
                                                 have q58 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 100000000 q56 q57 q55 rfl
                                                 have q59 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 6400000000 q56 q57 q58 rfl
                                                 have q60 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                   (Scale.grain P.s))))) 0 0 _ 204800000000 q56 q57 q59 rfl
                                                 have q61 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 6553600000000 q56 q57 q60 rfl
                                                 have q62 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 6553600000000 q56 q57 q61 rfl
                                                 let q63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                                                 have q64 := Grains.Proof.repay 1000000 6553600000000 13 q56 q57 (RankCircuits.Cash.Proof.node q63 (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q56)) (Grains.Proof.b_one 1000000 rfl) q62 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                 have q65 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                 have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q57) rfl
                                                 have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q56) rfl
                                                 have q68 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q57)
                                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
                                                 have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q67 q68
                                                 have q70 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q64 q65 q69
                                                 have q71 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 155 _ 155 _ _ (Grains.Proof.nil q2) rfl
                                                 have q72 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 155000000 RankCircuits.Cash.Proof.eps q57 q71 rfl
                                                 have q73 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 9920000000 RankCircuits.Cash.Proof.eps q57 q72 rfl
                                                 have q74 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                   (Scale.grain P.s))))) 0 0 _ 317440000000 RankCircuits.Cash.Proof.eps q57 q73 rfl
                                                 have q75 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                   (Scale.grain P.s)))) 0 0 _ 10158080000000 RankCircuits.Cash.Proof.eps q57 q74 rfl
                                                 have q76 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 10158080000000 RankCircuits.Cash.Proof.eps q57 q75 rfl
                                                 have q77 := Grains.Proof.repay 1000000 10158080000000 13 RankCircuits.Cash.Proof.eps q57 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q63) (Grains.Proof.b_one 1000000 rfl) q76 rfl
                                                   (@RankCircuits.Cash.Proof.aj ℝ _ _ q63)
                                                 have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q13 rfl
                                                 have q79 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                   ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q57)
                                                 have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q66 q79
                                                 have q81 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q77 q65 q80
                                                 have q82 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q57 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                 have q83 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q57)
                                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
                                                 have q84 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                   ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q57) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56))
                                                 have q85 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q82 q83) q84
                                                 have q86 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q70 q81 q85
                                                 have q87 := Grains.Proof.pre_pos _ 155 _ q10 Grains.Proof.eps_pos
                                                 have q88 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q87 rfl
                                                 have q89 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q57 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                 have q90 := @RankCircuits.Cash.Proof.aj ℝ q12 q63 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
                                                 have q91 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q63 (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1, 0⟩ q56))
                                                 have q92 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q89 q90) q91
                                                 have q93 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q86 q88 q92
                                                 have q95 := fun (q1 : (¬q2 ^ 100 + q2 ^ 45 ≤ q2 ^ 200 :)) => have q46 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q45
                                                   (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q54 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q46 q53 :);
                                                   have q94 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q54 q93 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                   (@RankCircuits.Cash.Proof.both ℝ _ _ _ q63 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q57 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q56 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                   (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q94 :)
                                                 exact Classical.byContradiction q95)),e⟩

namespace Act
variable {y z : State W} {t : P.Stamp}
variable (g : s.Act x p a y z t)
include g

/-- Main move has gap zero since it consumes only hero or native ports. -/
theorem gap : x.w.Gap 0 y.w :=
  g.exe.move.gap_special g.free.has.left g.free.special

theorem below : x.Below ((P.s.T : ℝ)^45) y :=
  g.walk.below (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 : ℝ := Nat.cast P.s.M
                    let q3 : ℝ := Nat.cast (Scale.T P.s)
                    have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                    have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                    have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                    have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                    have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
                    have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 64 _ q9))
                    have q12 := Grains.Proof.pre_pos _ 40 _ q11 Grains.Proof.eps_pos
                    let q13 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q13 (Nat.cast (SlotList.size (Bundle.slots a)))
                    have q15 := @RankCircuits.Cash.Proof.epsL ℝ q13 RankCircuits.Cash.Proof.eps
                    have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q15) rfl
                    have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q16
                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q15) rfl
                    have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                    have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q15) rfl
                    have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q2) q20
                    have q22 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Bundle.slots a))) 1 RankCircuits.Cash.Proof.eps)
                    have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q22) (@Eq.refl Bool true)
                    have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q14 q21 q23
                    have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q15) rfl
                    have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q15) rfl
                    have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q26
                    have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q25
                    have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q15) rfl
                    have q30 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q28 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q29
                    have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q15) rfl
                    have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
                    have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 1 q15) rfl
                    have q34 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q33
                    have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 11 11 q15) rfl
                    have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
                    have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 22 22 q15) rfl
                    have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
                    have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 44 1 q15) rfl
                    have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q13 q3) q39
                    have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre q3 45 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 (RankCircuits.Cash.Proof.normNeg _ _ _ q40 q41) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q44 := @RankCircuits.Cash.Rules.castNatPow ℝ q13 (Scale.T P.s) 40
                    have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 20 q15) rfl
                    have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q15) rfl
                    have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q46
                    have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q45
                    have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q13 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Bundle.slots a))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q50 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                      (Nat.cast (SlotList.size (Bundle.slots a))) 1 RankCircuits.Cash.Proof.eps))
                    have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q44 q48) (RankCircuits.Cash.Proof.normNeg _ _ _ q14 q49) q50
                    have q52 := @RankCircuits.Cash.Proof.sendCmp ℝ q13 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Bundle.slots a)) (Scale.T P.s ^ 40 :) (State.Free.size (free g))
                    have q53 := Grains.Proof.pre_pos _ 5 _ q10 Grains.Proof.eps_pos
                    have q54 := @RankCircuits.Cash.Proof.epsR ℝ q13 (RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps)
                    have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q54) rfl
                    have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 5 q22) rfl
                    have q57 := @RankCircuits.Cash.Proof.ajs ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                      ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Bundle.slots a))) 1 RankCircuits.Cash.Proof.eps)))
                    have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q55 q56 q57
                    have q59 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q51 q52) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q53 rfl) q58
                    have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 40 5 q15) rfl
                    have q62 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q61 q55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q64 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head q2 q3 1000000 _ (@Grains.Proof.tail _ q2 64 _ q9)) 0 5 _ 5 _ _ (Grains.Proof.nil q3) rfl
                    let q65 := RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps
                    have q66 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 5 0 _ 4999995 RankCircuits.Cash.Proof.eps q65 q64 rfl
                    let q67 := RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps
                    have q68 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 319999680 q67 q65 q66 rfl
                    have q69 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 10239989760 q67 q65 q68 rfl
                    have q70 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 327679672320 q67 q65 q69 rfl
                    have q71 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 327679672320 q67 q65 q70 rfl
                    have q72 := Grains.Proof.repay 1000000 327679672320 13 q67 q65 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (RankCircuits.Cash.Proof.leaf
                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q67)) (Grains.Proof.b_one 1000000 rfl) q71 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q73 := @RankCircuits.Cash.Proof.hpos ℝ q13 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                    have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q65) rfl
                    have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q13 q67) rfl
                    have q76 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q65) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
                    have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76
                    have q78 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q72 q73 q77
                    have q79 := Grains.Proof.pre_pos _ 5 _ q11 Grains.Proof.eps_pos
                    have q80 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q79 rfl
                    have q81 := @RankCircuits.Cash.Proof.aLeaf ℝ q13 q65 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                    have q82 := @RankCircuits.Cash.Proof.aj ℝ q13 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
                    have q83 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q78 q80 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q81 q82)
                    have q85 := fun (q1 : (¬Nat.cast (SlotList.size (Bundle.slots a)) * q2 ^ 5 ≤ q3 ^ 45 :)) => have q43 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q42
                      (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q60 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 q59 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                      (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                      have q63 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q12 rfl) q60 q62 :); have q84 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q83
                      (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q67 _ _ (@Eq.refl Bool true))
                      (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q84 :)
                    exact Classical.byContradiction q85))

theorem heroes : State.Heroes (t.one p.shape) :=
  fun _ => g.exe.mint.hero

/-- Output held freely, since newly minted port cannot clash with dormant. -/
theorem post : y.Free (t.one p.shape) := by
  refine ⟨(fun _ => Or.inr g.exe.mint.hero),by simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi]; 
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := Scale.T P.s ^ 40
                                                                       have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                       have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                                                       have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                       have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                         (Scale.grain P.s)))))
                                                                       have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                       have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                       have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                                                       have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                                                                       have q11 := Grains.Proof.pre_pos _ 40 _ q10 Grains.Proof.eps_pos
                                                                       let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                       have q13 := @RankCircuits.Cash.Rules.castNatPow ℝ q12 (Scale.T P.s) 40
                                                                       have q14 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                                                                       let q15 : ℝ := Nat.cast (Scale.T P.s)
                                                                       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 1 1 q14) rfl
                                                                       have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q16
                                                                       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 2 2 q14) rfl
                                                                       have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q17 q18
                                                                       have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 4 1 q14) rfl
                                                                       have q21 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q15) q20
                                                                       have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 5 5 q14) rfl
                                                                       have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                                                       have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 10 10 q14) rfl
                                                                       have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                                                       have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q15 _ _ _ 20 20 q14) rfl
                                                                       have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                                                       have q28 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q13 q27) (@RankCircuits.Cash.Proof.normOne ℝ q12)
                                                                         (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                       have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q15 40 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q31 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
                                                                       have q32 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q29 q30 q31
                                                                       have q33 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q28 q32
                                                                       have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q12 1) q33 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q29
                                                                         (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                                       have q36 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q15 40 RankCircuits.Cash.Proof.eps)
                                                                       have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q36 rfl
                                                                       have q39 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                                                       have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q42 := fun (q1 : ¬1 ≤ q2) => have q35 := (@RankCircuits.Cash.Proof.sendGap ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 1 rfl
                                                                         (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q38 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl)
                                                                         (RankCircuits.Cash.Proof.certify _ _ _ _ q34 q35) q37 :); have q41 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q38 q39 q40 :); (RankCircuits.Cash.Proof.hfalse q41 :)
                                                                       exact Classical.byContradiction q42),?_⟩
  intro j nn
  classical
  simp only [needs_prod]
  change needs (.single (.key (⟨p.shape,t⟩ : P.Port))) j + _ ≤ _
  rw [needs_single]
  split
  · next e =>
      cases e
      rw [g.walk.bill]
      have h := x.has _ nn
      rw [g.exe.mint.fresh,Nat.le_zero] at h
      rw [h,add_zero]
      exact g.exe.mint.copies
  · rw [zero_add]; exact y.has j nn

theorem toll_zero : (t.one p.shape).slots.total toll = 0 := by
  have src : t.source = none := g.exe.mint.source
  simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_stub, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,toll,src];
    rfl

end Act
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
