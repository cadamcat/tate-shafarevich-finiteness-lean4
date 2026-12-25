-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Piece
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable (s) (r : B.Play)

/-- Job or padding token. -/
abbrev Item (B : P.Book) (fast) := B.Job fast ⊕ P.C.Tok

variable {fast : Bool}

/-- Individual instruction. -/
@[implicit_reducible] def piece : Item B fast → P.Op :=
  Sum.elim s.job s.carry

def input : Item B fast → P.Cargo :=
  Sum.elim (fun j => j.trade.input.bag) (fun t => {t})

def output : Item B fast → P.Cargo :=
  Sum.elim (fun j => j.trade.output.bag) (fun t => {t})

def chargeItem : Item B fast → ℝ :=
  Sum.elim s.jobFee (fun _ => 0)

theorem piece_act : ∀ t : Item B fast, (s.piece t).Action s.mask (input t) (output t)
  | .inl _ => s.job_act _
  | .inr _ => s.carry_act _

variable (fast) (k : ℕ) (pad : SlotList P.C.Tok)

/-- k copies of job pool, plus padding items. -/
abbrev rack := SlotList.deck k (r.job fast) pad

/-- One fused instruction to process job copies while keeping padding. -/
@[implicit_reducible] def batch : P.Op :=
  .pi fun j => s.piece ((rack r fast k pad).slot j)

theorem rack_input :
    (rack r fast k pad).total input = k • r.load fast + pad.bag := by
  rw [rack,SlotList.total_deck,Book.Play.load,SlotList.bag_pi]; rfl

theorem rack_output :
    (rack r fast k pad).total output = k • r.unload fast + pad.bag := by
  rw [rack,SlotList.total_deck,Book.Play.unload,SlotList.bag_pi]; rfl

/-- Presents correct input and output cargo. -/
theorem batch_act :
    (s.batch r fast k pad).Action s.mask (k • r.load fast + pad.bag)
      (k • r.unload fast + pad.bag) := by
  rw [← rack_input, ← rack_output]
  exact Op.action_pi _ (fun j => s.piece_act ((rack r fast k pad).slot j))

theorem rack_fee :
    (rack r fast k pad).total s.chargeItem = if fast then 0 else k * s.resets r := by
  rw [rack,SlotList.total_deck,nsmul_eq_mul]
  change (k : ℝ) * (r.job fast).total s.jobFee + pad.total (fun _ => 0) = _
  rw [SlotList.total_const,smul_zero,add_zero]
  cases fast
  · rfl
  · simp [SlotList.total]

theorem rack_size (hi : k ≤ P.s.T^30) (sz : pad.size ≤ P.s.T^40) :
    (rack r fast k pad).size ≤ P.s.T^50 := by
  rw [rack,SlotList.size_deck]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := SlotList.size (r.job fast)
   let q3 := Scale.T P.s
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @RankCircuits.Cash.Rules.castNatAdd ℝ q4 (k * q2) (SlotList.size pad)
   have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast k)
   have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
   have q8 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)
   have q9 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 q8
   have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 (@Eq.refl Bool true)
   have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q7 q10
   have q12 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 k q2) q11
   have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (SlotList.size pad))
   have q14 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q12 q13 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q15 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   let q16 : ℝ := Nat.cast q3
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 1 1 q15) rfl
   have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q17
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 2 1 q15) rfl
   have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q19
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 3 3 q15) rfl
   have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 6 6 q15) rfl
   have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 12 12 q15) rfl
   have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 24 1 q15) rfl
   have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q27
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 25 25 q15) rfl
   have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
   have q31 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q3 50) q30
   have q32 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q31 (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q34 := RankCircuits.Cash.Proof.pre q16 50 RankCircuits.Cash.Proof.eps
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q35 q36
   have q38 := RankCircuits.Cash.Proof.normNeg ((RankCircuits.Cash.Proof.node (Nat.cast (q3 ^ 50)) RankCircuits.Cash.Proof.eps : ℝ) :) _ _ q32 q37
   have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q5 q14) q38 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 4 1 q15) rfl
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 2 2 q15) rfl
   have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q42
   have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q41
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 5 5 q15) rfl
   have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 10 10 q15) rfl
   have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 20 20 q15) rfl
   have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
   have q51 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q3 40) q50
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size pad)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q53 := RankCircuits.Cash.Proof.pre q16 40 RankCircuits.Cash.Proof.eps
   have q54 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size pad)) 1 RankCircuits.Cash.Proof.eps))
   have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q51 (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q52) q54
   have q56 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size pad) (q3 ^ 40 :) sz
   have q57 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53)
   have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q59 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34))
   have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q57 q58) q52 q59
   have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)))
   have q63 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q36
   have q64 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps))
   have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q6 q63 q64
   have q66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q65 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 k)
   have q67 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre q16 1 RankCircuits.Cash.Proof.eps)
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q67 rfl
   have q69 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q68
   have q70 := Eq.trans (@RankCircuits.Cash.Rules.castNatMul ℝ q4 2 q3) q69
   have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
     (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps))
   have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q71) q72
   have q74 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (2 * q3) (@Book.Play.job_size P B r fast)
   have q75 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q16 _ _ _ 1 q75) rfl
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
   have q78 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 1 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps)))
   have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q76 q77 q78
   have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q66 (RankCircuits.Cash.Proof.certify _ _ _ _ q73 q74) q79
   have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 7 7 q15) rfl
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 6 1 q15) rfl
   have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q83
   have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q82
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 14 1 q15) rfl
   have q87 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q16) q86
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 15 15 q15) rfl
   have q89 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q87 q88
   have q90 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 q3 30) q89
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q90 (RankCircuits.Cash.Proof.normNeg _ _ _ q6 q91) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q93 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge k (q3 ^ 30 :) hi
   have q94 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q95 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q94
   have q96 := Grains.Proof.lower _ _ _ q95 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q97 := Grains.Proof.lower _ _ _ q96 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q98 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q99 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q100 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q97 q98) (Grains.Proof.head _ _ _ _ q99)
   have q101 := Grains.Proof.lower _ _ _ q100 (@Grains.Proof.head _ q16 1000000 _ (@Grains.Proof.tail _ _ 64 _ q99))
   have q102 := Grains.Proof.pre_pos _ 1 _ q101 Grains.Proof.eps_pos
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 30 1 q15) rfl
   have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preR q16 _ _ _ 1 q75) rfl
   let q105 := RankCircuits.Cash.Proof.pre q16 31 RankCircuits.Cash.Proof.eps
   have q106 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q105) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre q16 1 (RankCircuits.Cash.Proof.pre
     (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)))
   have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q106
   have q108 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q92 q93) (Grains.Proof.pos (⟨2, 0, 0⟩) _ q102 rfl) q107
   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q16 1 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q110 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 q110
   have q112 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53))
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q105)
   have q113 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q111 q58) q112
   have q115 := Grains.Proof.step _ _ _ q100 (@Grains.Proof.head _ q16 1000000 _ (@Grains.Proof.tail _ _ 64 _ q99)) 40 50 _ 10 _ _ (Grains.Proof.nil q16) rfl
   have q116 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q97 q98) (Grains.Proof.head _ _ _ _ q99) 0 0 _ 10000000 q53 q34 q115 rfl
   have q117 := Grains.Proof.step _ _ _ q97 q98 0 0 _ 640000000 q53 q34 q116 rfl
   have q118 := Grains.Proof.step _ _ _ q96 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 20480000000 q53 q34 q117 rfl
   have q119 := Grains.Proof.step _ _ _ q95 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 655360000000 q53 q34 q118 rfl
   have q120 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q94 0 0 _ 655360000000 q53 q34 q119 rfl
   let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   have q122 := Grains.Proof.repay 1000000 655360000000 13 q53 q34 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q53) q121)
     (Grains.Proof.b_one 1000000 rfl) q120 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q123 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q53) rfl
   have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q34) rfl
   have q126 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)
   have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126
   have q128 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q122 q123 q127
   have q129 := Grains.Proof.step _ _ _ q100 (@Grains.Proof.head _ q16 1000000 _ (@Grains.Proof.tail _ _ 64 _ q99)) 31 50 _ 19 _ _ (Grains.Proof.nil q16) rfl
   have q130 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q97 q98) (Grains.Proof.head _ _ _ _ q99) 0 0 _ 19000000 q105 q34 q129 rfl
   have q131 := Grains.Proof.step _ _ _ q97 q98 0 0 _ 1216000000 q105 q34 q130 rfl
   have q132 := Grains.Proof.step _ _ _ q96 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 38912000000 q105 q34 q131 rfl
   have q133 := Grains.Proof.step _ _ _ q95 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1245184000000 q105 q34 q132 rfl
   have q134 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q94 0 0 _ 1245184000000 q105 q34 q133 rfl
   have q135 := Grains.Proof.repay 1000000 1245184000000 13 q105 q34 (RankCircuits.Cash.Proof.node q121 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q105))
     (Grains.Proof.b_one 1000000 rfl) q134 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q121)
   have q136 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q34) rfl
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q105) rfl
   have q139 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105)
   have q140 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q137 q138 q139
   have q141 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q135 q136 q140
   have q142 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q34 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q143 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)
   have q144 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q142 q143
   have q145 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (RankCircuits.Cash.Proof.leaf
     ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q34)) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105)
   have q146 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q144 q145
   have q147 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q128 q141 q146
   have q148 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q149 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q147 q148 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q150 := Grains.Proof.pre_pos _ 50 _ q101 Grains.Proof.eps_pos
   have q151 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q150 rfl
   have q152 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q34 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q153 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53)) q121
   have q154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 q153
   have q155 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q53)) q121)
     (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105)
   have q156 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q154 q155
   have q157 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q149 q151 q156
   have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q105 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q161 q36
   have q163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q162 q159 q36
   have q164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q163 q158 q36
   have q166 := fun (q1 : (¬k * q2 + SlotList.size pad ≤ q3 ^ 50 :)) => have q40 := (RankCircuits.Cash.Proof.certify _ _ _ _ q39 (@RankCircuits.Cash.Proof.sendGap ℝ _ ℕ _ _ _ (@Eq.refl Bool true)
     (@RankCircuits.Cash.Proof.negLE ℕ _ _ _ q1)) :); have q62 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q40 (RankCircuits.Cash.Proof.certify _ _ _ _ q55 q56) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q60 q61) :);
     have q81 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q62 q80 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
     have q114 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q81 q108 q113 :);
     have q165 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q114 q157 q164 :); (RankCircuits.Cash.Proof.hfalse q165 :)
   exact Classical.byContradiction q166)

/-- Batch net-risk bound with reset charges (zero for fast), plus slack. -/
theorem batch_cover (hi : k ≤ P.s.T^30)
    (on : B.On pad.bag) (sz : pad.size ≤ P.s.T^40) :
    s.Covered (s.batch r fast k pad) (if fast then 0 else k * s.resets r) := by
  rw [← s.rack_fee r fast k pad]
  apply fusion _ _ (rack_size _ _ _ _ hi sz)
  exact SlotList.all_deck k (r.job fast) pad (fun t => s.Priced (s.piece t) (s.chargeItem t))
    (fun _ => s.priced_job _) (fun j => s.priced_carry (.inl (on _ (pad.slot_mem j))))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
