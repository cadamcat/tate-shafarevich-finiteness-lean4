-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Pre
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Smooth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book} {v : Option P.K.V}

namespace Book

/-- Generators for averaging warm-ups. -/
abbrev Gen (B : P.Book) (v : Option P.K.V) := ↥(B.atoms v)

theorem gen_card (B : P.Book) (v : Option P.K.V) : Fintype.card (B.Gen v) ≤ P.s.M^3 :=
  (Fintype.card_coe _).trans_le (B.atoms_card v)

/-- Juxtaposition presenting a bag. -/
def scene (b : Multiset (B.Gen v)) : P.Question v :=
  Block.pi fun i => ((SlotList.ofBag b).slot i).val

/-- Juxtaposition class (additive). -/
def pile : Multiset (B.Gen v) →+ Pile P.C.tokens.Sym (P.K.ports v) where
  toFun b := (b.map fun a => a.val.pile).sum
  map_zero' := by simp
  map_add' := by simp

theorem scene_pile (b : Multiset (B.Gen v)) :
    (scene b).pile = pile b := by
  rw [scene,Block.pi_pile]
  exact ((SlotList.ofBag b).total_bag (·.val.pile)).trans
    (congrArg pile (SlotList.bag_ofBag b))

@[simp] theorem pile_singleton (a : B.Gen v) : pile {a} = a.val.pile := by simp [pile]

theorem pile_bag (l : SlotList (B.Gen v)) :
    pile l.bag = (Block.pi fun i => (l.slot i).val).pile := by
  rw [Block.pi_pile]; exact (l.total_bag (·.val.pile)).symm

theorem scene_fits (b : Multiset (B.Gen v)) :
    B.Fits (scene b).slots :=
  B.pi_fits fun _ => Subtype.property _

theorem scene_size (b : Multiset (B.Gen v)) :
    (scene b).slots.size ≤ b.card * P.s.M^5 := by
  let l := SlotList.ofBag b
  have e : b.card = Fintype.card l.I :=
    (congrArg Multiset.card (SlotList.bag_ofBag b)).symm.trans l.card_bag
  rw [e]; exact B.pi_size fun _ => Subtype.property _

end Book

namespace Seal

variable (s : Seal W B) (x : State W)

/-- Wallet price after masking, without warm-up. -/
def raw (A : P.Question v) := x.w.q.cost v (A.map s.mask.play)

/-- Background block from a bag. -/
def heat (b : Multiset (B.Gen v)) := (Book.scene b).map s.mask.play

/-- Raw price of juxtaposition, as function of bag. -/
def fare (b : Multiset (B.Gen v)) := s.raw x (Book.scene b)

theorem raw_congr {A D : P.Question v} (h : A.Same D) : s.raw x A = s.raw x D :=
  (h.map _).cost x.sound.invariant

theorem raw_nil : s.raw x (v := v) .nil = 0 :=
  ((Block.map_nil _).cost x.sound.invariant).trans (x.sound.cost_nil v)

theorem fare_eq {b : Multiset (B.Gen v)} {A : P.Question v} (h : Book.pile b = A.pile) :
    s.fare x b = s.raw x A :=
  s.raw_congr x (Block.pile_eq.mp ((Book.scene_pile b).trans h))

theorem fare_zero : s.fare x (v := v) 0 = 0 :=
  (s.fare_eq x (A := .nil) (by simp)).trans (s.raw_nil x)

theorem fare_add (a : Multiset (B.Gen v)) {b : Multiset (B.Gen v)} {A : P.Question v}
    (h : Book.pile b = A.pile) :
    s.fare x (a+b) = x.w.q.cost v ((s.heat a).prod (A.map s.mask.play)) :=
  (s.fare_eq x (A := (Book.scene a).prod A) (by rw [map_add,h,Block.prod_pile,Book.scene_pile])).trans
    ((Block.map_prod ..).cost x.sound.invariant)

variable {s x}

theorem Near.heat (n : s.Near x) {b : Multiset (B.Gen v)} (h : b.card ≤ P.s.T^60) :
    Warming x (v := v) (s.heat b) :=
  ⟨(Book.scene_size b).trans (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Multiset.card b * P.s.M ^ 5
                                  let q3 := Scale.T P.s
                                  let q4 := q3 ^ 100
                                  let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q6 := @RankCircuits.Cash.Rules.castNatMul ℝ q5 (Multiset.card b) (P.s.M ^ 5 :)
                                  have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast (Multiset.card b))
                                  have q8 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                  let q9 : ℝ := Nat.cast P.s.M
                                  have q10 := @RankCircuits.Cash.Proof.preB _ q5 q9 _ _ _ 1 1 q8
                                  have q11 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                  have q12 := @RankCircuits.Cash.Proof.normPowOne _ q5 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q9)
                                  have q13 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q12 q11
                                  have q14 := @RankCircuits.Cash.Proof.preB _ q5 q9 _ _ _ 2 2 q8
                                  have q15 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                  have q16 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q13 q15
                                  have q17 := @RankCircuits.Cash.Proof.preB _ q5 q9 _ _ _ 4 1 q8
                                  have q18 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                  have q19 := @RankCircuits.Cash.Proof.powSucc _ q5 _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q9) q18
                                  have q20 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 P.s.M 5) q19
                                  let q21 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Multiset.card b)) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                  have q22 := @RankCircuits.Cash.Proof.preR _ q5 q9 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q5 q21)
                                  have q23 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                  have q24 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ q7 q20 q23
                                  let q25 : ℝ := Nat.cast q3
                                  have q26 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 2 1 q8
                                  have q27 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                  have q28 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 1 1 q8
                                  have q29 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                  have q30 := @RankCircuits.Cash.Proof.normPowOne _ q5 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q25)
                                  have q31 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q30 q29
                                  have q32 := @RankCircuits.Cash.Proof.powSucc _ q5 _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q25) q27
                                  have q33 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 3 3 q8
                                  have q34 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                  have q35 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q32 q34
                                  have q36 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 6 6 q8
                                  have q37 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                  have q38 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q35 q37
                                  have q39 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 12 12 q8
                                  have q40 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                  have q41 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q38 q40
                                  have q42 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 24 1 q8
                                  have q43 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                  have q44 := @RankCircuits.Cash.Proof.powSucc _ q5 _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q25) q43
                                  have q45 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 25 25 q8
                                  have q46 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                  have q47 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q44 q46
                                  have q48 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 50 50 q8
                                  have q49 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                  have q50 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q47 q49
                                  have q51 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 100) q50
                                  let q52 := RankCircuits.Cash.Proof.pre q25 (nat_lit 100) RankCircuits.Cash.Proof.eps
                                  let q53 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q52
                                  have q54 := @RankCircuits.Cash.Proof.ajs ℝ q5 q53 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have q55 := @RankCircuits.Cash.Proof.normAdd _ q5 _ RankCircuits.Cash.Proof.eps _ _ _ q51 (@RankCircuits.Cash.Proof.normOne ℝ q5) q54
                                  have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q58 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                  have q59 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q56 q57 q58
                                  let q60 : ℝ := RankCircuits.Cash.Proof.node (Nat.cast q4) RankCircuits.Cash.Proof.eps
                                  have q61 := @RankCircuits.Cash.Proof.normNeg _ q5 q60 _ _ q55 q59
                                  let q62 := RankCircuits.Cash.Proof.pre q9 (nat_lit 5) q21
                                  let q63 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q62
                                  let q64 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps)
                                    (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q52)
                                  have q65 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (Eq.trans q6 q24) q61 (@RankCircuits.Cash.Proof.ajs ℝ q5 q63 q64)
                                  have q68 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 7 7 q8
                                  have q69 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                  have q70 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 6 1 q8
                                  have q71 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                                  have q72 := @RankCircuits.Cash.Proof.powSucc _ q5 _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q25) q71
                                  have q73 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q72 q69
                                  have q74 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 14 1 q8
                                  have q75 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                  have q76 := @RankCircuits.Cash.Proof.powSucc _ q5 _ _ _ _ _ q73 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q25) q75
                                  have q77 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 15 15 q8
                                  have q78 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                                  have q79 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q76 q78
                                  have q80 := @RankCircuits.Cash.Proof.preB _ q5 q25 _ _ _ 30 30 q8
                                  have q81 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
                                  have q82 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q79 q81
                                  have q83 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q5 q3 60) q82
                                  have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q85 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q7 q84
                                  let q86 := RankCircuits.Cash.Proof.pre q25 (nat_lit 60) RankCircuits.Cash.Proof.eps
                                  have q87 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                  have q88 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ q83 q85 q87
                                  have q89 := @RankCircuits.Cash.Proof.sendCmp ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (Multiset.card b) (q3 ^ 60 :) h
                                  have q90 := @RankCircuits.Cash.Proof.certify _ q5 _ _ _ _ q88 q89
                                  have q91 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                  have q92 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q91
                                  have q93 := Grains.Proof.lower _ _ _ q92 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                  have q94 := Grains.Proof.lower _ _ _ q93 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q95 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q96 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q97 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q94 q95) (Grains.Proof.head _ _ _ _ q96)
                                  have q98 := Grains.Proof.pre_pos _ 5 _ q97 Grains.Proof.eps_pos
                                  have q99 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                                  have q100 := @RankCircuits.Cash.Proof.preR _ q5 q9 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q5 q86)
                                  have q101 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                                  let q102 := RankCircuits.Cash.Proof.pre q9 (nat_lit 5) q86
                                  let q103 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q102
                                  let q104 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q62
                                  have q105 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q101 q99 (@RankCircuits.Cash.Proof.ajs ℝ q5 q103 q104)
                                  have q106 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q90 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q98 rfl) q105
                                  have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q108 := @RankCircuits.Cash.Proof.right0 ℝ q5 q104 q103 q63 RankCircuits.Cash.Proof.z q103 q107 (@RankCircuits.Cash.Proof.azl ℝ q5 q103)
                                  have q109 := @RankCircuits.Cash.Proof.left1 ℝ q5 q64 q63 (RankCircuits.Cash.Proof.node q104 q103) q103 (RankCircuits.Cash.Proof.node q64 q103) q108 (@RankCircuits.Cash.Proof.aj ℝ q5 q64 q103)
                                  have q111 := Grains.Proof.step _ _ _ q97 (@Grains.Proof.head q9 q25 1000000 _ (@Grains.Proof.tail _ q9 64 _ q96)) 60 100 _ 40 _ _ (Grains.Proof.nil q25) rfl
                                  have q112 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q94 q95) (Grains.Proof.head _ _ _ _ q96) 5 0 _ 39999995 q86 q52 q111 rfl
                                  have q113 := Grains.Proof.step _ _ _ q94 q95 0 0 _ 2559999680 q102 q52 q112 rfl
                                  have q114 := Grains.Proof.step _ _ _ q93 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                    (Scale.grain P.s))))) 0 0 _ 81919989760 q102 q52 q113 rfl
                                  have q115 := Grains.Proof.step _ _ _ q92 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 2621439672320 q102 q52 q114 rfl
                                  have q116 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q91 0 0 _ 2621439672320 q102 q52 q115 rfl
                                  let q117 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000, d := nat_lit 0 } q102
                                  have q118 := Grains.Proof.repay 1000000 2621439672320 13 q102 q52 (RankCircuits.Cash.Proof.node q53 q117) (Grains.Proof.b_one 1000000 rfl) q116 (@Eq.refl Bool true)
                                    (@RankCircuits.Cash.Proof.ajs ℝ q5 q117 q53)
                                  have q119 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                  have q120 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q52) rfl
                                  have q121 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                    (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) (@Eq.refl Bool true)
                                  let q122 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 999999999999999999999999999999999999999999999999999999999999999999999999999999 } q52
                                  let q123 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q102
                                  have q124 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q120 q121 (@RankCircuits.Cash.Proof.aj ℝ q5 q122 q123)
                                  have q125 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q118 q119 q124
                                  have q126 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                  have q127 := @RankCircuits.Cash.Proof.ajs ℝ q5 q122 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have q128 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q122) q123
                                  have q129 := @RankCircuits.Cash.Proof.left0 _ q5 _ _ _ _ _ q127 q128
                                  have q130 := @RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q125 q126 q129
                                  have q131 := Grains.Proof.lower _ _ _ q97 (@Grains.Proof.head q9 q25 1000000 _ (@Grains.Proof.tail _ q9 64 _ q96))
                                  have q132 := Grains.Proof.pre_pos _ 100 _ q131 Grains.Proof.eps_pos
                                  have q133 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q132 rfl
                                  have q134 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q53
                                  have q135 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q52 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                    (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                  have q136 := @RankCircuits.Cash.Proof.left1 _ q5 _ _ _ _ _ q135 q134
                                  have q137 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q53) q123
                                  have q138 := @RankCircuits.Cash.Proof.left0 _ q5 _ _ _ _ _ q136 q137
                                  have q139 := @RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q130 q133 q138
                                  have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q143 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q141 q142 q58
                                  have q144 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q143 q140 q58
                                  have q146 := fun (q1 : ¬q2 ≤ q4) => have q66 := (@RankCircuits.Cash.Proof.sendGap ℝ q5 ℕ (RankCircuits.Cash.embeddingNat ℝ) q4 q2 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                    have q67 := (@RankCircuits.Cash.Proof.certify ℝ q5 RankCircuits.Cash.Proof.Kind.ge q60 (Nat.cast q2) (RankCircuits.Cash.Proof.node q64 q63) q65 q66 :);
                                    have q110 := (@RankCircuits.Cash.Proof.hadd _ q5 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q67 q106 q109 :);
                                    have q145 := (@RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q110 q139 q144 :); (@RankCircuits.Cash.Proof.hfalse _ q5 q145 :)
                                  exact Classical.byContradiction q146)),n.ready.rich (Book.scene_fits b)⟩

theorem Near.fare_lip (n : s.Near x) (b : Multiset (B.Gen v)) (i : B.Gen v)
    (h : b.card ≤ P.s.T^60) :
    |s.fare x (b + {i}) - s.fare x b| ≤ (P.s.M : ℝ)^24 := by
  rw [s.fare_add x b (Book.pile_singleton i)]
  have t := B.atom i.property
  exact (n.warm_marginal (n.heat h) i.val t.toSmall (by (set_option backward.isDefEq.respectTransparency false in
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
                                                         exact Classical.byContradiction q22)) t.clamp).trans (by (set_option backward.isDefEq.respectTransparency false in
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
                                                                                                                   have q10 := Grains.Proof.pre_pos _ 21 _ q9 Grains.Proof.eps_pos
                                                                                                                   let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                                   have q12 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                                                                                                   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q12) rfl
                                                                                                                   have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _
                                                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2)) q13
                                                                                                                   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q12) rfl
                                                                                                                   have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
                                                                                                                   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q12) rfl
                                                                                                                   have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q17
                                                                                                                   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q12) rfl
                                                                                                                   have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                                                                                   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q12) rfl
                                                                                                                   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                                                                                                   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 20 q12) rfl
                                                                                                                   have q24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) q22 q23
                                                                                                                   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q12) rfl
                                                                                                                   have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 2 _ _ _ q14
                                                                                                                     (@RankCircuits.Cash.Proof.normAtom ℝ q11 q2) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                                                                     (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 2 1 q12) rfl)) q25
                                                                                                                   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q12) rfl
                                                                                                                   have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                                                                                                                   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q12) rfl
                                                                                                                   have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                                                                                                                   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                                                                                                                     (⟨0, 1, 0⟩) rfl
                                                                                                                   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 (RankCircuits.Cash.Proof.normNeg _ _ _ q30 q31)
                                                                                                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                                   have q34 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q2 21 RankCircuits.Cash.Proof.eps)
                                                                                                                   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                                                   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩)
                                                                                                                     (RankCircuits.Cash.Proof.preB q2 _ _ _ 21 3 q12) rfl
                                                                                                                   have q37 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q35 q36 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                                                   have q39 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 3 _ 3 _ _
                                                                                                                     (Grains.Proof.nil q2) rfl
                                                                                                                   let q40 := RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps
                                                                                                                   have q41 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 192 RankCircuits.Cash.Proof.eps q40 q39 rfl
                                                                                                                   have q42 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _
                                                                                                                     (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 6144 RankCircuits.Cash.Proof.eps q40 q41 rfl
                                                                                                                   have q43 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                                                                     (Scale.grain P.s)))) 0 0 _ 196608 RankCircuits.Cash.Proof.eps q40 q42 rfl
                                                                                                                   have q44 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 196608 RankCircuits.Cash.Proof.eps q40 q43 rfl
                                                                                                                   let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                                                                                                   have q46 := Grains.Proof.repay 1000000 196608 13 RankCircuits.Cash.Proof.eps q40 (RankCircuits.Cash.Proof.node
                                                                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q45)
                                                                                                                     (Grains.Proof.b_one 1000000 rfl) q44 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                                   have q47 := @RankCircuits.Cash.Proof.hpos ℝ q11
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                                                                   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _
                                                                                                                     (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q12 rfl
                                                                                                                   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩)
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                                     (@RankCircuits.Cash.Proof.epsR ℝ q11 q40) rfl
                                                                                                                   have q50 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q40)
                                                                                                                   have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q50
                                                                                                                   have q52 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q46 q47 q51
                                                                                                                   have q53 := Grains.Proof.pre_pos _ 3 _ q9 Grains.Proof.eps_pos
                                                                                                                   have q54 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q53 rfl
                                                                                                                   have q55 := @RankCircuits.Cash.Proof.aj ℝ q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q45
                                                                                                                   have q56 := @RankCircuits.Cash.Proof.aLeaf ℝ q11 q40
                                                                                                                     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                                     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                                                                     (⟨1, 0, 0⟩) rfl
                                                                                                                   have q57 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q52 q54
                                                                                                                     (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q56 q55)
                                                                                                                   have q59 := fun (q1 : (¬q2 * q2 ^ 20 ≤ q2 ^ 24 :)) =>
                                                                                                                     have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32
                                                                                                                     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q38 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos
                                                                                                                     (⟨1, 0, 0⟩) _ q10 rfl) q33 q37 :);
                                                                                                                     have q58 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 q57
                                                                                                                     (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q45 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q40 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                                                                                                     (RankCircuits.Cash.Proof.hfalse q58 :)
                                                                                                                   exact Classical.byContradiction q59))

end Seal

/-- Batch request: atom list per mode, repeat k times. -/
structure Ray (B : P.Book) where
  row (v : Option P.K.V) : SlotList (B.Gen v)
  size (v : Option P.K.V) : (row v).size ≤ 2 * P.s.T
  k : ℕ
  lo : P.s.T^12 ≤ k
  hi : k ≤ P.s.T^30

namespace Seal.Near

variable {s : Seal W B} {x : State W}
variable (n : s.Near x) (r : Ray B)

include n

/-- Smoothing setup on one mode; lip by marginal bound. -/
def window (v : Option P.K.V) : Window P (B.Gen v) where
  cost := s.fare x
  zero := s.fare_zero x
  lip := n.fare_lip
  card := B.gen_card v
  ray := (r.row v).bag
  size := ((r.row v).card_bag).trans_le (r.size v)
  k := r.k
  lo := r.lo
  hi := r.hi

end Seal.Near
end OAI.NumberTheory.EllipticRank.Inv.Palette
