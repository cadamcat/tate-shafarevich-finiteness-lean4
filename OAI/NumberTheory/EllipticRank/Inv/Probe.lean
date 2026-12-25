-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Book

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

/-- Cold block on tokens. -/
abbrev QueryBlock (P : Palette) := Block P.C.tokens.Sym Clock.dry

namespace Cabinet

/-- Small list of visible slots. Domain for marginals when quoting. -/
structure Small (C : P.Cabinet) (l : SlotList P.C.tokens.Slot) : Prop where
  size : l.size ≤ P.s.M^5
  fits : C.Fits l

/-- Small block, depth-clamped so price will be bounded. -/
structure Probe (C : P.Cabinet) {Q : Ports} (A : Block P.C.tokens.Sym Q) : Prop
    extends Small C A.slots where
  clamp : A.Clamp P.s.M

variable {C : P.Cabinet}

theorem Small.sub {l m} (h : C.Small l) (le : m.bag ≤ l.bag) : C.Small m :=
  ⟨(SlotList.size_mono le).trans h.size, SlotList.All.sub h.fits le⟩

theorem small_of_menu {m : P.Menu} (inc : m.keys ⊆ C.tokens) {l} (h : m.fits l) :
    C.Small l := by
  refine ⟨h.1, SlotList.All.imp h.2 ?_⟩
  rintro (t|_)
  · exact Or.imp (fun ht => inc ht) id
  · exact id

theorem small_single {s} (h : Catalog.Slot.All C.Visible s) : C.Small (.single s) :=
  ⟨by rw [SlotList.size_single]; (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := P.s.M ^ 5
                                  have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                  have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                                  have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                  have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                  have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                                  have q10 := Grains.Proof.pre_pos _ 5 _ q9 Grains.Proof.eps_pos
                                  let q11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q12 := @RankCircuits.Cash.Rules.castNatPow ℝ q11 P.s.M 5
                                  have q13 := @RankCircuits.Cash.Proof.epsL ℝ q11 RankCircuits.Cash.Proof.eps
                                  let q14 : ℝ := Nat.cast P.s.M
                                  have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 1 1 q13) rfl
                                  have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q15
                                  have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 2 2 q13) rfl
                                  have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                  have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q14 _ _ _ 4 1 q13) rfl
                                  have q20 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q11 q14) q19
                                  have q21 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (Eq.trans q12 q20) (@RankCircuits.Cash.Proof.normOne ℝ q11) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                  have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 (RankCircuits.Cash.Proof.pre q14 5 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q24 := @RankCircuits.Cash.Proof.azl ℝ q11 RankCircuits.Cash.Proof.z
                                  have q25 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q23 q24
                                  have q26 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q21 q25
                                  have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q11 1) q26 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                  have q29 := @RankCircuits.Cash.Proof.epsR ℝ q11 (RankCircuits.Cash.Proof.pre q14 5 RankCircuits.Cash.Proof.eps)
                                  have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                  have q32 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                                  have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q11 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q35 := fun (q1 : ¬1 ≤ q2) => have q28 := (@RankCircuits.Cash.Proof.sendGap ℝ q11 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 1 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                    have q31 := (Grains.Proof.reduce _ _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q10 rfl) (RankCircuits.Cash.Proof.certify _ _ _ _ q27 q28) q30 :);
                                    have q34 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31 q32 q33 :); (RankCircuits.Cash.Proof.hfalse q34 :)
                                  exact Classical.byContradiction q35), fun _ => h⟩

theorem small_key {t} (h : C.Visible t) : C.Small (.single (.key t)) :=
  small_single h

theorem Knows.small {f : P.C.Fork} (h : C.Knows f) : C.Small f.input.slots :=
  ⟨show f.src.size ≤ _ by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := P.s.M ^ 5
                           let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (SlotList.size (Catalog.Fork.src f)))
                           have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                           let q6 : ℝ := Nat.cast P.s.M
                           have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q5) rfl
                           have q8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q7
                           have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q5) rfl
                           have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q5) rfl
                           have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q8 q9) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) q10
                           have q12 := Eq.trans (@RankCircuits.Cash.Rules.castNatPow ℝ q3 P.s.M 5) q11
                           have q13 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q12 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                           have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q15 := RankCircuits.Cash.Proof.pre q6 5 RankCircuits.Cash.Proof.eps
                           have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q17 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                           have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q16 q17
                           have q19 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast q2) RankCircuits.Cash.Proof.eps) _ _ q13 q18
                           have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q19 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           have q22 := @RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Catalog.Fork.src f)) P.s.M (GoodFork.size (good h))
                           have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Catalog.Fork.src f))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q24 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
                           have q25 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size
                             (Catalog.Fork.src f))) 1 RankCircuits.Cash.Proof.eps))
                           have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q23) q25
                           have q28 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                           have q29 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q28
                           have q30 := Grains.Proof.lower _ _ _ q29 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                           have q31 := Grains.Proof.lower _ _ _ q30 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q32 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q33 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                           have q34 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q31 q32) (Grains.Proof.head _ _ _ _ q33) 1 5 _ 4 _ _ (Grains.Proof.nil q6) rfl
                           have q35 := Grains.Proof.step _ _ _ q31 q32 0 0 _ 256 q24 q15 q34 rfl
                           have q36 := Grains.Proof.step _ _ _ q30 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 8192 q24 q15 q35 rfl
                           have q37 := Grains.Proof.step _ _ _ q29 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 262144 q24 q15 q36 rfl
                           have q38 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 262144 q24 q15 q37 rfl
                           have q39 := Grains.Proof.repay 1000000 262144 13 q24 q15 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf
                             ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q24)) (Grains.Proof.b_one 1000000 rfl) q38 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                           have q40 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                           have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q15) rfl
                           have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                             (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q24) rfl
                           have q43 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                           have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q42 q43
                           have q45 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 q40 q44
                           have q46 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                           have q47 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q45 q46 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                           have q48 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q31 q32) (Grains.Proof.head _ _ _ _ q33)
                           have q49 := Grains.Proof.pre_pos _ 5 _ q48 Grains.Proof.eps_pos
                           have q50 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q49 rfl
                           have q51 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q15 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                             (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                           have q52 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                           have q53 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                             (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24))
                           have q54 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q51 q52) q53
                           have q55 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q47 q50 q54
                           have q57 := fun (q1 : ¬SlotList.size (Catalog.Fork.src f) ≤ q2) => have q21 := (@RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) q2 (SlotList.size (Catalog.Fork.src f)) rfl
                             (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q27 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q20 q21) (RankCircuits.Cash.Proof.certify _ _ _ _ q26 q22)
                             (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q56 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 q55 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q24 _ _ rfl) q17) q17) :);
                             (RankCircuits.Cash.Proof.hfalse q56 :)
                           exact Classical.byContradiction q57), fits_of_lot h.src⟩

theorem visible_offer (C : P.Cabinet) (s : P.C.Slot) :
    (P.C.offer.slot s).All C.Visible := by
  cases s with
  | key k => exact show C.Visible (.seed k) from .inr ⟨k,rfl⟩
  | aux _ => trivial

theorem fits_fresh (C : P.Cabinet) (l : SlotList P.C.Slot) :
    C.Fits (l.map P.C.offer.slot) :=
  fun _ => visible_offer ..

theorem fits_nil (C : P.Cabinet) : C.Fits (.nil _) := SlotList.all_nil

theorem fits_pi {ι : Type} [Fintype ι] {l : ι → SlotList P.C.tokens.Slot}
    (h : ∀ i, C.Fits (l i)) : C.Fits (.pi l) :=
  (SlotList.all_pi ..).mpr h

end Cabinet

theorem Book.probe (B : P.Book) {j} (h : j ∈ B.joints) (i) :
    B.Probe (j.list.slot i) :=
  ⟨⟨j.size_slot i,B.fits h i⟩,j.clamp i⟩

theorem Book.small (B : P.Book) {j} (h : j ∈ B.joints) :
    B.Small (Block.pi j.list.slot).slots :=
  ⟨j.total, Cabinet.fits_pi (B.fits h)⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette
