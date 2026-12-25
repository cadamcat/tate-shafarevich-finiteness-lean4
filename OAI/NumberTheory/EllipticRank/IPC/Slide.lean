-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Beam
public import OAI.NumberTheory.EllipticRank.LEX.Skim
public import OAI.NumberTheory.EllipticRank.Inv.Pay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

section

variable {g : Grid} {α β : Shape g}
    {a : E.Ω → (α.prod β).Label} {x : E.Ω → α.Label} {y : E.Ω → β.Label}
    {X : Exact E.Ω} {d : ℝ}

lemma tap_left (h : tap a d ≤ X) : tap (left a) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun r => by unfold left; rw [t.eq h]
lemma tap_right (h : tap a d ≤ X) : tap (right a) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun r => by unfold right; rw [t.eq h]
lemma tap_zip (l : tap x d ≤ X) (r : tap y d ≤ X) : tap (zip x y) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun _ => by unfold zip; rw [t.eq l,t.eq r]
lemma of_zip_left (y : E.Ω → β.Label) (h : tap (zip x y) d ≤ X) : tap x d ≤ X :=
  tap_left h
lemma of_zip_right (x : E.Ω → α.Label) (h : tap (zip x y) d ≤ X) : tap y d ≤ X :=
  tap_right h
lemma tap_zero : tap (0 : E.Ω → α.Label) d ≤ X :=
  Test.exact_le.mpr fun _ _ _ => rfl

end

variable {α : Shape P.g} {T : D.Stage}

lemma err_nn (s : P.W.Slot) : 0 ≤ werr s := by
  cases s with
  | key k => exact k.stamp.nn
  | aux => simp only [werr]; (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 ((Scale.H P.s)⁻¹)) q3
                              have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))
                              have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                              have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                              have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
                              have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                              have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q13 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                              have q14 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q13)
                              have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13))
                              have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                              have q17 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                              have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q13)))
                              have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q16 q17) (Grains.Proof.head _ _ _ _ q18)
                              have q20 := Grains.Proof.pre_pos _ 1 _ q19 Grains.Proof.eps_pos
                              have q21 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                              have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Scale.H P.s) _ _ _ 1 q21) rfl
                              have q24 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)
                              have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Scale.H P.s) _ _ _ 1 q24) rfl
                              have q26 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                              have q27 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Scale.H P.s)) (@Cash.Proof.normAtom ℝ q2 ((Scale.H P.s)⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q20 rfl) q25 q26
                              have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                              have q29 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps))
                              have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                              have q31 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.H P.s) 1 (Cash.Proof.pre (Scale.H P.s)⁻¹ 1 Cash.Proof.eps)))
                              have q32 := Cash.Proof.heqMul _ _ _ q27 (Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q31)
                              have q34 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                              have q35 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q37 := fun (q1 : ¬0 ≤ Scale.dust P.s) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hmul _ _ _ _ _ q7 (Grains.Proof.pos
                                (⟨1, 0, 0⟩) _ q20 rfl) q22 :); have q33 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q23 q32 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                                have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q33 q34 q35 :); (Cash.Proof.hfalse q36 :)
                              exact Classical.byContradiction q37)

lemma we_nn (a : Bundle P.W α) : 0 ≤ we a := Finset.sum_nonneg fun _ _ => err_nn _

namespace Stage

lemma Sound.slide_many (g : T.Sound) {a} (m : a ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.Bid none (T.base a + tray a d) (∑ x ∈ a, (d * wrate x.slot + werr x.slot)) := by
  induction a using Finset.induction_on with
  | empty =>
    have z : T.τ.p T.foot = 0 := by simpa using g.good.zero
    simpa [z] using g.good.bid
  | @insert x a n ih =>
    obtain ⟨j,k⟩ := Finset.insert_subset_iff.mp m
    have b := (g.slide j d).bid.mono (g.linear x j d h)
    rw [Finset.sum_insert n]
    refine b.stitch (ih k) (.add (.retain_plain ?_ ?_) (.sum ?_))
    · exact (T.base_le_base (by simp)).trans Test.fst_le
    · rw [base_stamp]
      exact (T.base_le_base (by simp)).trans Test.fst_le
    · intro y i
      rcases Finset.mem_insert.mp i with rfl|p
      · exact .tap d 0 Test.snd_le ((T.in_base j n).trans Test.fst_le) (by simp)
      exact .tap 0 d ((T.in_base (k p) (by simp; grind)).trans Test.fst_le)
        ((in_tray p d).trans Test.snd_le) (by simp)

end Stage
namespace Draw
variable (a : Bundle P.W α) (x : D.Draw a.slots)

lemma at_zero (m : x.box ⊆ T.box) : tap (x.beam a) ≤ T.foot :=
  (x.tray_to_beam a 0).trans ((tray_mono m _).trans Test.snd_le)

lemma at_side (m : x.box ⊆ T.box) {s} (d : Disjoint x.box s) :
    tap (x.beam a) ≤ T.base s :=
  (x.tray_to_beam a 0).trans (by rw [← T.base_union m d.symm]; exact Test.snd_le)

lemma reset (m : x.box ⊆ T.box) : T.foot ≤ T.base x.box + tap (x.beam a) := by
  rw [← T.restore m]
  exact add_le_add le_rfl (x.beam_to_tray a 0)

lemma slide_good (g : T.Safe) (m : x.box ⊆ T.box) (d) :
    T.τ.Good (T.base x.box + tap (x.beam a) d) :=
  g.good.transfer (.blind (by
    simpa [tap] using Test.both (T.base_le x.box) (x.at_zero a m)))
    (.blind (by simpa [tap] using x.reset a m))

lemma slide (g : T.Sound) (m : x.box ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.Bid none (T.base x.box + tap (x.beam a) d) (d * wr a + we a) := by
  have b := g.slide_many m h
  rw [x.sum_box,Finset.sum_add_distrib,← Finset.mul_sum] at b
  exact b.down (add_le_add le_rfl (x.tray_to_beam a d))

lemma slide_price (g : T.Sound) (m : x.box ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.p (T.base x.box + tap (x.beam a) d) ≤ d * wr a + we a :=
  (x.slide a g m h).cold (x.slide_good a g.toSafe m d)

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
