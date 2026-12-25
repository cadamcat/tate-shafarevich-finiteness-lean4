-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Aligned
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Convex
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Masking

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open scoped Classical

/-- Pre-quote: with cold alignment to state, not yet requiring hot additivity. -/
structure Pre (s : Seal W B) (x : State W) (p : P.Table) : Prop where
  aligned : s.Aligned x p
  blanket : P.Blanket p
  menu {m : P.Menu} : m.keys ⊆ B.tokens → Prices E m p

theorem pre_convex : Convex ℝ {p | s.Pre x p} := by
  apply Blend.convex
  intro m p q l r
  refine ⟨?_,l.blanket.blend m r.blanket,fun h => (l.menu h).blend m (r.menu h)⟩
  intro A h
  apply m.eq (l.aligned A h) (r.aligned A h) <;> (first
                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                     have qq1 := @Blend.val m (p { c := A.c, v := none, s := A.s, t := A.t }) (q { c := A.c, v := none, s := A.s, t := A.t })
                                                     exact @id (Blend.Mix m (Db.cost p none A) (Db.cost q none A) (Db.cost (Blend.of m p q) none A)) qq1)
                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                     exact @Blend.const m (State.value x s.mask A)))

/-- Suffices to add hot joints. -/
theorem Pre.quote {p} (h : s.Pre x p) (n : s.Near x)
    (hot : ∀ j ∈ B.joints, j.v ≠ none → j.Adds p) :
    B.Quoted E p where
  blanket := h.blanket
  menu := h.menu
  cut := h.aligned.cut n
  joint := fun {j} m => if e : j.v = none then h.aligned.joint m e n else hot j m e

variable (s x)

/-- Played marginal prices on Small slots; zero elsewhere. -/
def pre (ws : Warm P) : P.Table :=
  fun q => if B.Small q.c.toSlotList then x.w.spread ws s.mask q else 0

variable (ws : Warm P)

theorem apply_pre {c : Ctx P.C.tokens.Sym} (h : B.Small c.toSlotList) (v r t) :
    s.pre x ws ⟨c,v,r,t⟩ = x.w.spread ws s.mask ⟨c,v,r,t⟩ :=
  if_pos h

theorem pre_cost (v) (A : P.Question v) (h : B.Small A.slots) :
    (s.pre x ws).cost v A = x.w.quotes ws s.mask v A :=
  s.apply_pre x ws (c := A.c) h _ _ _

theorem pre_align : s.Aligned x (s.pre x ws) :=
  fun A h => (s.pre_cost x ws none A h).trans (x.sound.quotes_cold ..)

theorem pre_invariant : Db.Invariant (s.pre x ws) where
  mono c v r r' t t' h := by
    dsimp only [pre]; split
    · exact (x.sound.spread_invariant ws s.mask).mono c v h
    · exact le_rfl
  reindex := by
    intro c d e v r t
    have g : B.Small c.toSlotList ↔ B.Small d.toSlotList :=
      ⟨fun h => h.sub e.bag.ge,fun h => h.sub e.bag.le⟩
    dsimp only [pre]
    simp only [g]
    split
    · exact (x.sound.spread_invariant ws s.mask).reindex e v r t
    · rfl

/-- A warm-up made of abundant slots. -/
def Warming (x : State W) {v} (A : Block P.W.Sym (P.K.ports v)) : Prop :=
  A.slots.size ≤ P.s.T ^ 100 ∧ x.w.Rich ((P.s.T : ℝ)^300) A.slots

variable {s x ws}

namespace Near

variable (n : s.Near x)

include n

theorem warm_has {v A} (h : Warming x (v := v) A) {l} (g : B.Small l) :
    x.w.Has (A.slots.prod (l.map s.mask.play.slot)) := by
  refine (h.2.prod (n.ready.rich g.fits)).has ?_
  rw [SlotList.size_prod,SlotList.size_map]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := SlotList.size (Block.slots A)
   let q3 : ℝ := Nat.cast (Scale.T P.s)
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q5) rfl
   have q7 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q6
   have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q5) rfl
   have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q5) rfl
   have q10 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q7 q8) q9
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q5) rfl
   have q12 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q11
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q5) rfl
   have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
   have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 18 q5) rfl
   have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q14 q15
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 36 1 q5) rfl
   have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q17
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 37 37 q5) rfl
   have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
   have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 74 1 q5) rfl
   have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q21
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 75 75 q5) rfl
   have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 150 150 q5) rfl
   have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
   let q27 := RankCircuits.Cash.Proof.pre q3 300 RankCircuits.Cash.Proof.eps
   have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @RankCircuits.Cash.Rules.castNatAdd ℝ q4 q2 (SlotList.size l)
   have q30 := Eq.trans q29 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q31 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
   let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   let q33 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   let q34 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size l)) 1 RankCircuits.Cash.Proof.eps
   have q35 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q33 q32) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
   have q36 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q32 q33) q35
   have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q30 (RankCircuits.Cash.Proof.normNeg _ _ _ q26 q28) q36
   have q39 := @RankCircuits.Cash.Rules.castNatPow ℝ q4 (Scale.T P.s) 100
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q5) rfl
   have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q3 2 _ _ _ q7 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 2 1 q5) rfl)) q40
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q5) rfl
   have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q5) rfl
   have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q43 q44
   have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q5) rfl
   have q47 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q46
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q5) rfl
   have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q48
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q5) rfl
   have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q50
   have q52 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast q2)
   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q54 := RankCircuits.Cash.Proof.pre q3 100 RankCircuits.Cash.Proof.eps
   have q55 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q39 q51) (RankCircuits.Cash.Proof.normNeg _ _ _ q52 q53) q55
   have q57 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 (Scale.T P.s ^ 100 :) (@And.left _ _ h)
   let q59 : ℝ := Nat.cast P.s.M
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q59 _ _ _ 2 2 q5) rfl
   have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q5) rfl)) q60
   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q59 _ _ _ 4 1 q5) rfl
   have q63 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q59) q62
   have q64 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q4 P.s.M 5) q63
   have q65 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast (SlotList.size l))
   have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q67 := RankCircuits.Cash.Proof.pre q59 5 RankCircuits.Cash.Proof.eps
   have q68 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
   have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q64 (RankCircuits.Cash.Proof.normNeg _ _ _ q65 q66) q68
   have q70 := @RankCircuits.Cash.Proof.sendCmp ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size l) (P.s.M ^ 5 :) (Cabinet.Small.size g)
   have q72 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q73 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q72
   have q74 := Grains.Proof.lower _ _ _ q73 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q75 := Grains.Proof.lower _ _ _ q74 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q76 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q77 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q78 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q75 q76) (Grains.Proof.head _ _ _ _ q77)
   have q79 := Grains.Proof.step _ _ _ q78 (@Grains.Proof.head q59 q3 1000000 _ (@Grains.Proof.tail _ q59 64 _ q77)) 100 300 _ 200 _ _ (Grains.Proof.nil q3) rfl
   have q80 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q75 q76) (Grains.Proof.head _ _ _ _ q77) 0 0 _ 200000000 q54 q27 q79 rfl
   have q81 := Grains.Proof.step _ _ _ q75 q76 0 0 _ 12800000000 q54 q27 q80 rfl
   have q82 := Grains.Proof.step _ _ _ q74 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 409600000000 q54 q27 q81 rfl
   have q83 := Grains.Proof.step _ _ _ q73 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 13107200000000 q54 q27 q82 rfl
   have q84 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 13107200000000 q54 q27 q83 rfl
   let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q86 := Grains.Proof.repay 1000000 13107200000000 13 q54 q27 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q54) q85)
     (Grains.Proof.b_one 1000000 rfl) q84 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q87 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q54) rfl
   have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
   let q90 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27
   have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@RankCircuits.Cash.Proof.aj ℝ q4 q90 q91)
   have q93 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q86 q87 q92
   have q94 := Grains.Proof.step _ _ _ q78 (@Grains.Proof.head q59 q3 1000000 _ (@Grains.Proof.tail _ q59 64 _ q77)) 0 300 _ 300 _ _ (Grains.Proof.nil q3) rfl
   have q95 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q75 q76) (Grains.Proof.head _ _ _ _ q77) 5 0 _ 299999995 RankCircuits.Cash.Proof.eps q27 q94 rfl
   have q96 := Grains.Proof.step _ _ _ q75 q76 0 0 _ 19199999680 q67 q27 q95 rfl
   have q97 := Grains.Proof.step _ _ _ q74 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 614399989760 q67 q27 q96 rfl
   have q98 := Grains.Proof.step _ _ _ q73 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 19660799672320 q67 q27 q97 rfl
   have q99 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q72 0 0 _ 19660799672320 q67 q27 q98 rfl
   have q100 := Grains.Proof.repay 1000000 19660799672320 13 q67 q27 (RankCircuits.Cash.Proof.node q85 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q67))
     (Grains.Proof.b_one 1000000 rfl) q99 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ q85)
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q67) rfl
   let q102 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67
   have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q101 (@RankCircuits.Cash.Proof.aj ℝ q4 q91 q102)
   have q104 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q100 q87 q103
   have q105 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q27 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q27
   have q107 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q105 (@RankCircuits.Cash.Proof.aj ℝ q4 q90 q106)
   have q108 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q90 q106) q102
   have q109 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q107 q108
   have q110 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q93 q104 q109
   have q111 := Grains.Proof.lower _ _ _ q78 (@Grains.Proof.head q59 q3 1000000 _ (@Grains.Proof.tail _ q59 64 _ q77))
   have q112 := Grains.Proof.pre_pos _ 300 _ q111 Grains.Proof.eps_pos
   have q113 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q112 rfl
   have q114 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q110 q113 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q102 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q90 q106 _ q85 _
     (@RankCircuits.Cash.Proof.aLeaf ℝ _ q27 _ _ _ rfl) (@RankCircuits.Cash.Proof.aj ℝ _ q90 q85)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q102))
   have q116 := fun (q1 : (¬Nat.cast (q2 + SlotList.size l) ≤ q3 ^ 300 :)) => have q38 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q58 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q38 (RankCircuits.Cash.Proof.certify _ _ _ _ q56 q57) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q33 q32 _ _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q33 _) q53 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q71 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q58
     (RankCircuits.Cash.Proof.certify _ _ _ _ q69 q70) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q66 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q115 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q71 q114 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q102 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q33 q90 q85 _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q54 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q27 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q67 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
     (RankCircuits.Cash.Proof.hfalse q115 :)
   exact Classical.byContradiction q116)

/-- Marginal bound uniform in the warm-up. -/
theorem warm_marginal {v A} (h : Warming x (v := v) A)
    (D : P.Question v) (g : B.Small D.slots) {d : ℝ} (hd : 0 ≤ d) (c : D.Clamp d) :
    |x.w.q.cost v (A.prod (D.map s.mask.play)) - x.w.q.cost v A| ≤
      d * (P.s.M : ℝ) ^ 20 :=
  (x.sound.marginal v _ _ (n.warm_has h g) hd (c.map _)).trans
    (mul_le_mul_of_nonneg_left ((n.ready.total_le g.fits).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : ℝ := Nat.cast (SlotList.size (Block.slots D))
                                                                     let q3 : ℝ := Nat.cast P.s.M
                                                                     have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                     have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                                                                     have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                     have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q9 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9)
                                                                     have q11 := Grains.Proof.pre_pos _ 5 _ q10 Grains.Proof.eps_pos
                                                                     let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                     have q13 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                                                                     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q13) rfl
                                                                     have q15 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q14
                                                                     have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q13) rfl
                                                                     have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q15 q16
                                                                     have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q13) rfl
                                                                     have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q3) q18
                                                                     let q20 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                     have q21 := RankCircuits.Cash.Proof.preR q3 _ _ _ 5 (@RankCircuits.Cash.Proof.epsR ℝ q12 q20)
                                                                     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                                     have q23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q19 q22
                                                                     have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q13) rfl
                                                                     have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 5 _ _ q19 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                       (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 5 5 q13) rfl)) q24
                                                                     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q23 (RankCircuits.Cash.Proof.normNeg _ _ _ q25 q26) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 15 q13) rfl
                                                                     have q30 := RankCircuits.Cash.Proof.preL q3 _ _ _ 5 (@RankCircuits.Cash.Proof.epsL ℝ q12 q20)
                                                                     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                                                     have q32 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 q20)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                       (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps))
                                                                     have q33 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q31 q29 q32
                                                                     have q35 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Block.slots D)) (P.s.M ^ 5 :)
                                                                       (Cabinet.Small.size g)
                                                                     have q36 := @RankCircuits.Cash.Rules.castNatPow ℝ q12 P.s.M 5
                                                                     have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q38 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q37
                                                                     have q39 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps))
                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
                                                                     have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q36 q19) q38 q39
                                                                     have q42 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
                                                                     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 10 q13) rfl
                                                                     have q45 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q43 q44 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                     have q47 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q9) 0 10 _ 10 _ _ (Grains.Proof.nil q3) rfl
                                                                     let q48 := RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps
                                                                     have q49 := Grains.Proof.step _ _ _ q7 q8 0 0 _ 640 RankCircuits.Cash.Proof.eps q48 q47 rfl
                                                                     have q50 := Grains.Proof.step _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s))))) 0 0 _ 20480 RankCircuits.Cash.Proof.eps q48 q49 rfl
                                                                     have q51 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s)))) 0 0 _ 655360 RankCircuits.Cash.Proof.eps q48 q50 rfl
                                                                     have q52 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q4 0 0 _ 655360 RankCircuits.Cash.Proof.eps q48 q51 rfl
                                                                     let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                                                                     have q54 := Grains.Proof.repay 1000000 655360 13 RankCircuits.Cash.Proof.eps q48 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q53) (Grains.Proof.b_one 1000000 rfl) q52 rfl
                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                     have q55 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q13 rfl
                                                                     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q48) rfl
                                                                     have q58 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q48)
                                                                     have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q58
                                                                     have q60 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q54 q55 q59
                                                                     have q61 := Grains.Proof.pre_pos _ 10 _ q10 Grains.Proof.eps_pos
                                                                     have q62 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q61 rfl
                                                                     have q63 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q53
                                                                     have q64 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q48 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 0⟩) rfl
                                                                     have q65 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q60 q62 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q64 q63)
                                                                     have q67 := fun (q1 : (¬q2 * q3 ^ 5 ≤ q3 ^ 20 :)) => have q28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27
                                                                       (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q34 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q28 q33 :);
                                                                       have q41 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q34 (RankCircuits.Cash.Proof.certify _ _ _ _ q40 q35) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q37
                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q46 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
                                                                       (⟨1, 0, 0⟩) _ q11 rfl) q41 q45 :); have q66 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q65
                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q53 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _ rfl)
                                                                       (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q66 :)
                                                                     exact Classical.byContradiction q67))) hd)

variable (warm : ∀ v, Warming x (v := v) (back ws v))
include warm

theorem blanket : P.Blanket (s.pre x ws) where
  toInvariant := s.pre_invariant ..
  fresh := (s.pre_align x ws).fresh n
  bound v A d hd c := by
    by_cases h : B.Small A.slots
    · rw [s.pre_cost x ws _ _ h]
      exact n.warm_marginal (warm v) A h hd c
    · have e : (s.pre x ws).cost v A = 0 :=
        if_neg (show ¬ B.Small A.c.toSlotList from h)
      rw [e]; (set_option backward.isDefEq.respectTransparency false in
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
               have q16 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
               have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q16
               let q18 := RankCircuits.Cash.Proof.pre d 1 RankCircuits.Cash.Proof.eps
               have q19 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
               have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q17 q19
               have q21 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q20 hd
               have q22 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
               have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q22
               have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
               have q25 := Grains.Proof.lower _ _ _ q24 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
               have q26 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
               have q27 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
               have q28 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q25 q26) (Grains.Proof.head _ _ _ _ q27)
               have q29 := Grains.Proof.pre_pos _ 20 _ q28 Grains.Proof.eps_pos
               have q30 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
               have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q30) rfl
               have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q31
               have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q30) rfl
               have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
               have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q30) rfl
               have q36 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q34 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q35
               have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q30) rfl
               have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
               have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q30) rfl
               have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q39
               have q41 := RankCircuits.Cash.Proof.preR q2 _ _ _ 20 (@RankCircuits.Cash.Proof.epsR ℝ q4 q18)
               have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
               have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 d) q40 q42
               have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 20 q18) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|0|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q43 q44) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
               have q47 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps)
               have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q47 rfl
               have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q47 rfl
               have q52 := RankCircuits.Cash.Proof.preL q2 _ _ _ 20 (@RankCircuits.Cash.Proof.epsL ℝ q4 q18)
               have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q52 rfl
               have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
               have q59 := fun (q1 : (¬|0| ≤ d * q2 ^ 20 :)) => have q46 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q57 := (fun
                 (q15 : @RankCircuits.Cash.Proof.Holds ℝ _ RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |0| 1 RankCircuits.Cash.Proof.eps))) =>
                 have q50 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q15 q49) q48 :); have q51 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q46 q50 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q5
                 (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q54 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q29 rfl) q51 q53 :);
                 have q56 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q21 q54 q55 :); (RankCircuits.Cash.Proof.hfalse q56 :) :); (Or.elim (Or.imp q10 q13 (And.right (And.right q14))) q57 q57 :)
               exact Classical.byContradiction q59)

theorem supports (c : Ctx P.C.tokens.Sym) (h : B.Small c.toSlotList) :
    Db.Local (s.pre x ws) c (P.s.M : ℝ)⁻¹ := by
  have t := x.sound.spread_core ws s.mask c (fun v => n.warm_has (warm v) h)
  exact {
    zero v := by rw [s.apply_pre x ws h]; exact t.zero v
    stitch g := by simp only [s.apply_pre x ws h]; exact t.stitch g
    scale k hk r a := by simp only [s.apply_pre x ws h]; exact t.scale k hk r a
    upper := (s.pre_align x ws).upper n c h }

/-- Menu prices, including extras via `honors`. -/
theorem prices {m : P.Menu} (inc : m.keys ⊆ B.tokens) :
    Prices E m (s.pre x ws) where
  supports c h := n.supports warm c (Cabinet.small_of_menu inc h)
  cap t h := (s.pre_align x ws).cap n (.inl (inc h))
  abs_self t h := (s.pre_align x ws).diag n (.inl (inc h))
  extra := subset_convexHull ℝ _ <|
    x.sound.honors m s.mask ws _ x.ink
      (fun v => by change (((back ws (some v)).slots.size) : ℝ) ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 : ℝ := Nat.cast (SlotList.size (Block.slots (back ws (some v))))
                                                                      let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                      have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Scale.H P.s)
                                                                      let q5 := RankCircuits.Cash.Proof.pre (Scale.H P.s) 1 RankCircuits.Cash.Proof.eps
                                                                      have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      let q7 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                      let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                      have q9 := @RankCircuits.Cash.Proof.aj ℝ q3 q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                                      have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q6) q9
                                                                      have q12 := @RankCircuits.Cash.Rules.castNatPow ℝ q3 (Scale.T P.s) 100
                                                                      have q13 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                      let q14 : ℝ := Nat.cast (Scale.T P.s)
                                                                      have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
                                                                      have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
                                                                      have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 1 q13) rfl
                                                                      have q18 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q14) q17
                                                                      have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 3 3 q13) rfl
                                                                      have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                                                      have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 6 6 q13) rfl
                                                                      have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                                                      have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 12 12 q13) rfl
                                                                      have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                                                                      have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 24 1 q13) rfl
                                                                      have q26 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q24 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q14) q25
                                                                      have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 25 25 q13) rfl
                                                                      have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                                                                      have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 50 50 q13) rfl
                                                                      have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                                                                      have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                      let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                      have q33 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 q8 q32 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q31
                                                                      let q34 := RankCircuits.Cash.Proof.pre q14 100 RankCircuits.Cash.Proof.eps
                                                                      have q35 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) q32
                                                                      have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q12 q30) q33 q35
                                                                      have q37 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Block.slots (back ws (some v))))
                                                                        (Scale.T P.s ^ 100 :) (And.left (warm (some v)))
                                                                      have q39 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                      have q40 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q39
                                                                      have q41 := Grains.Proof.lower _ _ _ q40 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                      have q42 := Grains.Proof.lower _ _ _ q41 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                        (Scale.grain P.s)))))
                                                                      have q43 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                      have q44 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                      have q45 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q42 q43) (Grains.Proof.head _ _ _ _ q44)
                                                                      have q46 := Grains.Proof.lower _ _ _ q45 (@Grains.Proof.head _ q14 1000000 _ (@Grains.Proof.tail _ _ 64 _ q44))
                                                                      have q47 := Grains.Proof.lower _ _ _ q46 (@Grains.Proof.head q14 _ 1000000 _ (@Grains.Proof.tail _ q14 1000000 _ (@Grains.Proof.tail _ _ 64 _ q44)))
                                                                      have q48 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q14 _ 1000000 _ (@Grains.Proof.tail _ q14 1000000 _ (@Grains.Proof.tail _ _ 64 _ q44)))
                                                                      have q49 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q14 _ 1000000 _ (@Grains.Proof.tail _ q14 1000000 _ (@Grains.Proof.tail _ _ 64 _ q44)))
                                                                      have q50 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49) 0 1 _ 1 _ _ (Grains.Proof.nil (Scale.H P.s)) rfl
                                                                      have q51 := Grains.Proof.step _ _ _ q47 q48 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q5 q50 rfl
                                                                      have q52 := Grains.Proof.step _ _ _ q46 (@Grains.Proof.head q14 _ 1000000 _ (@Grains.Proof.tail _ q14 1000000 _
                                                                        (@Grains.Proof.tail _ _ 64 _ q44))) 0 0 _ 1000000000000 RankCircuits.Cash.Proof.eps q5 q51 rfl
                                                                      have q53 := Grains.Proof.step _ _ _ q45 (@Grains.Proof.head _ q14 1000000 _
                                                                        (@Grains.Proof.tail _ _ 64 _ q44)) 100 0 _ 999999999999999900 RankCircuits.Cash.Proof.eps q5 q52 rfl
                                                                      have q54 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q42 q43) (Grains.Proof.head _ _ _ _ q44) 0 0 _ 999999999999999900000000 q34 q5 q53 rfl
                                                                      have q55 := Grains.Proof.step _ _ _ q42 q43 0 0 _ 63999999999999993600000000 q34 q5 q54 rfl
                                                                      have q56 := Grains.Proof.step _ _ _ q41 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                        (Scale.grain P.s))))) 0 0 _ 2047999999999999795200000000 q34 q5 q55 rfl
                                                                      have q57 := Grains.Proof.step _ _ _ q40 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                        (Scale.grain P.s)))) 0 0 _ 65535999999999993446400000000 q34 q5 q56 rfl
                                                                      have q58 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                        (@Scale.grain _))) 0 0 _ 65535999999999993446400000000 q34 q5 q57 rfl
                                                                      have q59 := Grains.Proof.repay 1000000 65535999999999993446400000000 13 q34 q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                        ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q34) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5))
                                                                        (Grains.Proof.b_one 1000000 rfl) q58 rfl (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                      have q60 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                      have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q34) rfl
                                                                      have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q5) rfl
                                                                      let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                                                                      have q64 := @RankCircuits.Cash.Proof.aj ℝ q3 q63 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q5)
                                                                      have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q62 q64
                                                                      have q66 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q59 q60 q65
                                                                      have q67 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q47 q48) (Grains.Proof.head _ _ _ _ q49)
                                                                      have q68 := Grains.Proof.pre_pos _ 1 _ q67 Grains.Proof.eps_pos
                                                                      have q69 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q68 rfl
                                                                      have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                        (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                        (⟨1, 0, 0⟩) rfl
                                                                      have q71 := @RankCircuits.Cash.Proof.aj ℝ q3 q63 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                                      have q72 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q66 q69 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q70 q71)
                                                                      have q74 := fun (q1 : ¬q2 ≤ Scale.H P.s) => have q11 := (@RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q10
                                                                        (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q38 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q11 (RankCircuits.Cash.Proof.certify _ _ _ _ q36 q37)
                                                                        (@RankCircuits.Cash.Proof.left0 ℝ _ q8 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q32 q8 _ _ q31 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q73 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 q72
                                                                        (@RankCircuits.Cash.Proof.both ℝ _ _ _ q63 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q5 _ _ rfl)
                                                                        (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q73 :)
                                                                      exact Classical.byContradiction q74))
      (fun v _ h => n.warm_has (warm v) (Cabinet.small_of_menu inc h))
      (fun v A h => s.pre_cost x ws v A (Cabinet.small_of_menu inc h))

omit warm in
/-- Pre-quote using any suitable warm-up. -/
theorem pre (hw : ∀ v, Warming x (v := some v) (ws v)) :
    s.Pre x (s.pre x ws) := by
  have h : ∀ v, Warming x (v := v) (back ws v)
    | none => ⟨by rw [back]; simp only [_root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_eq, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.card_bag, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.port_seed, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.l_wrap, _root_.OAI.NumberTheory.EllipticRank.Inv.Coupon.slots_saw, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Stamp.l_one, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_mk, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_pi, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_aux, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_read, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Slot.all_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Catalog.Fork.l_input, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusI, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_nil, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Rename.slots_ctx, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.l_portfolio, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_map, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_turn, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_minusK, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_diff, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Tape.slots_block, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_prod, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.supply_key, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_copies, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_nil, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_noop, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_pi, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_key, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Ctx.slots_tap, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_map, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.l_fuse, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.map_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.all_prod, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.size_ofFamily, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_c, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.total_single, _root_.OAI.NumberTheory.EllipticRank.Gems.SlotList.bag_ofBag, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Mask.slot_aux, _root_.OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.needs_single, _root_.OAI.NumberTheory.EllipticRank.Gems.Bundle.slots_proj, _root_.OAI.NumberTheory.EllipticRank.Gems.Block.slots_pi,Nat.zero_le], x.w.rich_nil _⟩
    | some v => hw v
  exact ⟨s.pre_align x ws, n.blanket h, n.prices h⟩

end Near
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
