-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Seal
public import OAI.NumberTheory.EllipticRank.Inv.Route.Cargo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Mask

/-- Mask a cargo. -/
def load (μ : P.Mask) : P.Cargo →+ Multiset P.Port where
  toFun m := m.map μ.port
  map_zero' := rfl
  map_add' := Multiset.map_add _

theorem load_singleton (μ : P.Mask) (t) : μ.load {t} = {μ.port t} :=
  Multiset.map_singleton _ _

variable {α : Shape P.g}

/-- Reference bundle b presents cargo m through the mask. -/
def Represents (μ : P.Mask) (b : Bundle P.W α) (m : P.Cargo) : Prop :=
  b.l.bag = μ.load m

theorem represents (μ : P.Mask) (a : Bundle P.C.tokens α) :
    μ.Represents (μ.portfolio a) a.l.bag :=
  SlotList.bag_map ..

variable {μ : P.Mask} {b : Bundle P.W α} {m : P.Cargo}

namespace Represents
variable (e : μ.Represents b m)
include e

theorem bag : b.l.bag = μ.load m := e

theorem unique {β} {b' : Bundle P.W β} (e' : μ.Represents b' m) :
    b.l.bag = b'.l.bag := e.bag.trans e'.bag.symm

theorem vol : α.vol = volume m := by
  have h : α.vol = dot (fun t : P.Port => t.shape.vol) b.l.bag :=
    b.vol.trans (dot_bag (fun t : P.Port => t.shape.vol) b.l).symm
  rw [h,e.bag]
  exact dot_map ..

theorem size : b.slots.size = m.card := by
  change b.l.size = _
  rw [← SlotList.card_bag,e.bag]
  exact Multiset.card_map ..

theorem all {p : P.Port → Prop} (h : ∀ t ∈ m, p (μ.port t)) :
    b.l.All p := by
  rw [SlotList.all_bag,e.bag]
  rintro _ ht
  obtain ⟨_,g,rfl⟩ := Multiset.mem_map.mp ht
  exact h _ g

end Represents
end Mask

namespace Seal
variable {s : Seal W B} {x : State W} {α : Shape P.g}

/-- Reference portfolio in working range. -/
structure Frame (s : Seal W B) (b : Bundle P.W α) : Prop where
  size : b.slots.size ≤ P.s.T^40
  all : b.l.All fun a => ∃ t, B.Visible t ∧ s.mask.port t = a

variable {b : Bundle P.W α} {m : P.Cargo}

/-- Thus any presentation in frame if cargo small and in cabinet. -/
theorem frame (s : Seal W B) (e : s.mask.Represents b m) (on : B.On m)
    (size : m.card ≤ P.s.T^40) : s.Frame b :=
  ⟨e.size.trans_le size,e.all fun t h => ⟨t,.inl (on _ h),rfl⟩⟩

namespace Frame
variable (f : s.Frame b)
include f

theorem rich (n : s.Near x) : x.w.Rich ((P.s.T : ℝ)^300) b.slots :=
  show b.l.All _ from f.all.imp (by rintro _ ⟨_,h,rfl⟩; exact n.ready.plenty h)

theorem has (n : s.Near x) : x.w.Has b.slots :=
  (f.rich n).has (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : ℝ := Nat.cast (Scale.T P.s)
                      have q3 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                      have q4 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q3
                      have q5 := Grains.Proof.lower _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                      have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                      have q7 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                      have q8 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                      have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8)
                      have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8))
                      have q11 := Grains.Proof.pre_pos _ 40 _ q10 Grains.Proof.eps_pos
                      let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Nat.cast (SlotList.size (Bundle.slots b)))
                      have q14 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                      have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q14) rfl
                      have q16 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q15
                      have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q14) rfl
                      have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                      have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 4 q14) rfl
                      have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                      have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 8 1 q14) rfl
                      have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q21
                      have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 9 9 q14) rfl
                      have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                      have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 18 18 q14) rfl
                      have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                      have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 36 1 q14) rfl
                      have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q26 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q27
                      have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 37 37 q14) rfl
                      have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                      have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 74 1 q14) rfl
                      have q32 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q30 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) q31
                      have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 75 75 q14) rfl
                      have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
                      have q35 := RankCircuits.Cash.Proof.preB q2 _ _ _ 150 150 q14
                      have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                      have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q36
                      have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre q2 300 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q39 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 (RankCircuits.Cash.Proof.normNeg _ _ _ q37 q38) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                      have q41 := @RankCircuits.Cash.Rules.castNatPow ℝ q12 (Scale.T P.s) 40
                      have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q14) rfl
                      have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 4 _ _ _ q18 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q2) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.preB ℝ _ q2 _ _ _ 4 1 q14) rfl)) q42
                      have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q14) rfl
                      have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q43 q44
                      have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 20 q14) rfl
                      have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q46
                      have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Bundle.slots b))) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q49 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 40 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                        (RankCircuits.Cash.Proof.pre (Nat.cast (SlotList.size (Bundle.slots b))) 1 RankCircuits.Cash.Proof.eps))
                      have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q41 q47) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q48) q49
                      have q51 := @RankCircuits.Cash.Proof.sendCmp ℝ q12 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Bundle.slots b)) (Scale.T P.s ^ 40 :) (size f)
                      have q53 := @RankCircuits.Cash.Proof.epsR ℝ q12 (RankCircuits.Cash.Proof.pre q2 40 RankCircuits.Cash.Proof.eps)
                      have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                      have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 40 260 q14) rfl
                      have q56 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q54 q55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q58 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ q2 1000000 _ (@Grains.Proof.tail _ _ 64 _ q8)) 0 260 _ 260 _ _ (Grains.Proof.nil q2) rfl
                      let q59 := RankCircuits.Cash.Proof.pre q2 260 RankCircuits.Cash.Proof.eps
                      have q60 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q6 q7) (Grains.Proof.head _ _ _ _ q8) 0 0 _ 260000000 RankCircuits.Cash.Proof.eps q59 q58 rfl
                      have q61 := Grains.Proof.step _ _ _ q6 q7 0 0 _ 16640000000 RankCircuits.Cash.Proof.eps q59 q60 rfl
                      have q62 := Grains.Proof.step _ _ _ q5 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                        (Scale.grain P.s))))) 0 0 _ 532480000000 RankCircuits.Cash.Proof.eps q59 q61 rfl
                      have q63 := Grains.Proof.step _ _ _ q4 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 17039360000000 RankCircuits.Cash.Proof.eps q59 q62 rfl
                      have q64 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q3 0 0 _ 17039360000000 RankCircuits.Cash.Proof.eps q59 q63 rfl
                      have q65 := Grains.Proof.repay 1000000 17039360000000 13 RankCircuits.Cash.Proof.eps q59 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59)) (Grains.Proof.b_one 1000000 rfl) q64 rfl
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q66 := @RankCircuits.Cash.Proof.hpos ℝ q12 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                      have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q14 rfl
                      have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                        (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q59) rfl
                      have q69 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                        ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q59)
                      have q70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q67 q68 q69
                      have q71 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q65 q66 q70
                      have q72 := Grains.Proof.pre_pos _ 260 _ q10 Grains.Proof.eps_pos
                      have q73 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q72 rfl
                      have q74 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q59 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                        (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                      have q75 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
                      have q76 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q71 q73 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q74 q75)
                      have q78 := fun (q1 : (¬Nat.cast (SlotList.size (Bundle.slots b)) ≤ q2 ^ 300 :)) => have q40 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                        have q52 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q40 (RankCircuits.Cash.Proof.certify _ _ _ _ q50 q51) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q48
                        (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q57 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q52 q56 :);
                        have q77 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q76 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ q59 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q77 :)
                      exact Classical.byContradiction q78))

theorem we_low : we b ≤ 1 / (P.s.T : ℝ)^400 :=
  (SlotList.total_bound (l := b.slots) (f := werr) (r := 1 / (P.s.T : ℝ)^500) (f.all.imp
    (q := fun a : P.Port => a.stamp.err ≤ 1 / (P.s.T : ℝ)^500) (by
    rintro _ ⟨_,h,rfl⟩; exact s.near_base.ready.err h))).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 : ℝ := Nat.cast (SlotList.size (Bundle.slots b))
                                                                    let q3 : ℝ := Nat.cast (Scale.T P.s)
                                                                    let q4 := q3 ^ 500
                                                                    let q5 := q3 ^ 400
                                                                    have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                    have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
                                                                    have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                    have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q11 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                    have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11)
                                                                    have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11))
                                                                    have q14 := Grains.Proof.pre_pos _ 40 _ q13 Grains.Proof.eps_pos
                                                                    have q15 := Grains.Proof.pre_pos _ 400 _ q13 Grains.Proof.eps_pos
                                                                    let q16 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                    let q17 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q17) (@Eq.refl Bool true)
                                                                    have q19 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q4⁻¹)) q18
                                                                    have q20 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q4) q19
                                                                    have q21 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q16 q17)
                                                                    have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 (@Eq.refl Bool true)
                                                                    have q23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q20 q22
                                                                    let q24 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                    have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q24) (@Eq.refl Bool true)
                                                                    have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q16) (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q5⁻¹)) q25
                                                                    have q27 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q16 1 q5) q26
                                                                    have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q29 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q5) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q27 q28
                                                                    have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q23 q29 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                    have q32 := Grains.Proof.pre_pos _ 500 _ q13 Grains.Proof.eps_pos
                                                                    have q33 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q24 RankCircuits.Cash.Proof.eps q24 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                                                    have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 (@Eq.refl Bool true)
                                                                    let q35 := RankCircuits.Cash.Proof.pre q2 1 q17
                                                                    have q36 := RankCircuits.Cash.Proof.preR q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q35)
                                                                    have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
                                                                    let q38 := RankCircuits.Cash.Proof.pre q3 500 q35
                                                                    have q39 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 q24)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
                                                                    have q40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q34 q37 q39
                                                                    have q42 := @RankCircuits.Cash.Proof.epsL ℝ q16 RankCircuits.Cash.Proof.eps
                                                                    have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q42) rfl
                                                                    have q44 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q43
                                                                    have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q42) rfl
                                                                    have q46 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q45
                                                                    have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q42) rfl
                                                                    have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
                                                                    have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q42) rfl
                                                                    have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q49
                                                                    have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q42) rfl
                                                                    have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                                                    have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q42) rfl
                                                                    have q54 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q52 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q53
                                                                    have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q42) rfl
                                                                    have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
                                                                    have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 1 q42) rfl
                                                                    have q58 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q56 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q57
                                                                    have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 31 31 q42) rfl
                                                                    have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q59
                                                                    have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 62 62 q42) rfl
                                                                    have q62 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q61
                                                                    have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 124 1 q42) rfl
                                                                    have q64 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q63
                                                                    have q65 := RankCircuits.Cash.Proof.preB q3 _ _ _ 125 125 q42
                                                                    have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                                                    have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q66
                                                                    have q68 := RankCircuits.Cash.Proof.preB q3 _ _ _ 250 250 q42
                                                                    have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                                                    have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q69
                                                                    have q71 := RankCircuits.Cash.Proof.preL q3 _ _ _ 500 (@RankCircuits.Cash.Proof.epsL ℝ q16 q17)
                                                                    have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                                                    have q73 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 q17)) (RankCircuits.Cash.Proof.leaf
                                                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                    have q74 := Grains.Proof.invert _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q72 q73
                                                                    have q75 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q17 RankCircuits.Cash.Proof.eps q17 1 (@RankCircuits.Cash.Proof.epsR ℝ q16 q17)
                                                                    let q76 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                    have q77 := @RankCircuits.Cash.Proof.preL ℝ _ q3 q17 q76 q35 500 q75
                                                                    have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q77 (@Eq.refl Bool true)
                                                                    have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q16 q76) (@Eq.refl Bool true)
                                                                    have q80 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38)
                                                                    have q81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q79 q78 q80
                                                                    have q83 := RankCircuits.Cash.Proof.preB q3 _ _ _ 500 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                                                    have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
                                                                    have q85 := @RankCircuits.Cash.Proof.preR ℝ _ q3 q76 RankCircuits.Cash.Proof.eps q76 400 (@RankCircuits.Cash.Proof.epsR ℝ q16 q76)
                                                                    have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
                                                                    let q87 := RankCircuits.Cash.Proof.pre q3 900 q24
                                                                    let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 400 q76)
                                                                    have q89 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87) q88
                                                                    have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q86 q89
                                                                    have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q42) rfl
                                                                    have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q42) rfl
                                                                    have q94 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q93
                                                                    have q95 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q94 q92
                                                                    have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q42) rfl
                                                                    have q97 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q96
                                                                    have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q42) rfl
                                                                    have q99 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q97 q98
                                                                    have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q42) rfl
                                                                    have q101 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q99 q100
                                                                    have q102 := RankCircuits.Cash.Proof.preB q3 _ _ _ 100 100 q42
                                                                    have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                                                                    have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q101 q103
                                                                    have q105 := RankCircuits.Cash.Proof.preB q3 _ _ _ 200 200 q42
                                                                    have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                                                    have q107 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q104 q106
                                                                    have q108 := RankCircuits.Cash.Proof.preL q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q16 q24)
                                                                    have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
                                                                    have q110 := @RankCircuits.Cash.Proof.ajs ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 400 q24)) (RankCircuits.Cash.Proof.leaf
                                                                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                    have q111 := Grains.Proof.invert _ _ _ _ _ q107 (@RankCircuits.Cash.Proof.normAtom ℝ q16 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q109 q110
                                                                    have q112 := @RankCircuits.Cash.Proof.epsL ℝ q16 (RankCircuits.Cash.Proof.pre q3 500 RankCircuits.Cash.Proof.eps)
                                                                    have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q112 rfl
                                                                    have q114 := RankCircuits.Cash.Proof.preB q3 _ _ _ 400 500 (@RankCircuits.Cash.Proof.epsR ℝ q16 q24)
                                                                    have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
                                                                    let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 500 RankCircuits.Cash.Proof.eps)
                                                                    have q117 := @RankCircuits.Cash.Proof.aj ℝ q16 q116 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87)
                                                                    have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q115 q117
                                                                    have q120 := RankCircuits.Cash.Proof.preB q3 _ _ _ 400 100 q42
                                                                    have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 rfl
                                                                    have q122 := RankCircuits.Cash.Proof.preL q3 _ _ _ 400 (@RankCircuits.Cash.Proof.epsL ℝ q16 q76)
                                                                    have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                                                                    have q124 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q121 q123 (@RankCircuits.Cash.Proof.aj ℝ q16 q116 q88)
                                                                    have q126 := @RankCircuits.Cash.Rules.castNatPow ℝ q16 (Scale.T P.s) 40
                                                                    have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q42) rfl
                                                                    have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q42) rfl
                                                                    have q129 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q128
                                                                    have q130 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.normAtom ℝ q16 q3) q127
                                                                    have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q42) rfl
                                                                    have q132 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q130 q131
                                                                    have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q42) rfl
                                                                    have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q133
                                                                    have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 20 q42) rfl
                                                                    have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q134 q135
                                                                    have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q16 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q138 := @RankCircuits.Cash.Proof.normNeg ℝ _ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
                                                                      (@RankCircuits.Cash.Proof.normAtom ℝ q16 q2) q137
                                                                    have q139 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps))
                                                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
                                                                    have q140 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q126 q136) q138 q139
                                                                    have q141 := @RankCircuits.Cash.Proof.sendCmp ℝ q16 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (SlotList.size (Bundle.slots b))
                                                                      (Scale.T P.s ^ 40 :) (size f)
                                                                    have q142 := RankCircuits.Cash.Proof.certify _ _ _ _ q140 q141
                                                                    have q144 := @RankCircuits.Cash.Proof.epsR ℝ q16 (RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps)
                                                                    have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
                                                                    have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 40 60 q42) rfl
                                                                    have q147 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q145 q146 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                    have q149 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ q3 1000000 _ (@Grains.Proof.tail _ _ 64 _ q11)) 0 60 _ 60 _ _ (Grains.Proof.nil q3) rfl
                                                                    let q150 := RankCircuits.Cash.Proof.pre q3 60 RankCircuits.Cash.Proof.eps
                                                                    have q151 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q11) 0 0 _ 60000000 RankCircuits.Cash.Proof.eps q150 q149 rfl
                                                                    have q152 := Grains.Proof.step _ _ _ q9 q10 0 0 _ 3840000000 RankCircuits.Cash.Proof.eps q150 q151 rfl
                                                                    have q153 := Grains.Proof.step _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                      (Scale.grain P.s))))) 0 0 _ 122880000000 RankCircuits.Cash.Proof.eps q150 q152 rfl
                                                                    have q154 := Grains.Proof.step _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                      (Scale.grain P.s)))) 0 0 _ 3932160000000 RankCircuits.Cash.Proof.eps q150 q153 rfl
                                                                    have q155 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q6 0 0 _ 3932160000000 RankCircuits.Cash.Proof.eps q150 q154 rfl
                                                                    let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                                                    have q157 := Grains.Proof.repay 1000000 3932160000000 13 RankCircuits.Cash.Proof.eps q150 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                      ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ RankCircuits.Cash.Proof.eps) q156) (Grains.Proof.b_one 1000000 rfl) q155 rfl
                                                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                    have q158 := @RankCircuits.Cash.Proof.hpos ℝ q16 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                    have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) q42 rfl
                                                                    have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                      (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q16 q150) rfl
                                                                    have q161 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                      ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q150)
                                                                    have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q160 q161
                                                                    have q163 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q157 q158 q162
                                                                    have q164 := Grains.Proof.pre_pos _ 60 _ q13 Grains.Proof.eps_pos
                                                                    have q165 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q164 rfl
                                                                    have q166 := @RankCircuits.Cash.Proof.aj ℝ q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q156
                                                                    have q167 := @RankCircuits.Cash.Proof.aLeaf ℝ q16 q150 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                      (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                      (⟨1, 0, 0⟩) rfl
                                                                    have q168 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q167 q166
                                                                    have q169 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q163 q165 q168
                                                                    have q171 := fun (q1 : ¬q2 * (1 / q4) ≤ 1 / q5) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30
                                                                      (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q41 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q40 :);
                                                                      have q82 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q41 (RankCircuits.Cash.Proof.heqMul _ _ _ q74 q81)
                                                                      (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true))
                                                                      (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q91 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q82
                                                                      (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q90 :); have q119 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q91
                                                                      (RankCircuits.Cash.Proof.heqMul _ _ _ q111 q118) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q88 _ q116 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q116 _ _ _ q116
                                                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ q87 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q116)) (@RankCircuits.Cash.Proof.aj ℝ _ q116 q88)) :);
                                                                      have q125 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q15 rfl) q119 q124 :);
                                                                      have q143 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q125 q142 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q137
                                                                      (@RankCircuits.Cash.Proof.azr ℝ _ _)) :); have q148 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q143 q147 :);
                                                                      have q170 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q148 q169 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q156 _ _ _
                                                                      (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q150 _ _ (@Eq.refl Bool true))
                                                                      (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); (RankCircuits.Cash.Proof.hfalse q170 :)
                                                                    exact Classical.byContradiction q171))

end Frame
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
