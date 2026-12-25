-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Wedge
public import OAI.NumberTheory.EllipticRank.IPC.Shadow
public import OAI.NumberTheory.EllipticRank.IPC.Carousel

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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable {T : D.Stage} {A : D.Press a true n}

open Stage
namespace Fit

lemma cable (h : A.Fit T) (i : Fin n)
    (y : D.Draw a.slots) (my : y.box ⊆ T.box)
    (d : Disjoint (A.x.nth i).box y.box)
    (l : (A.post T).τ.Live (A.post T).foot (right (y.beam a)))
    {f : E.Seat D.machine.fuel} (m : f.root ∉ (A.post T).τ.roots) :
    (A.post T).wireAt f (right (y.beam a)) (A.out i) ≤ A.stamp.rate + A.stamp.err := by
  have ty := typed_right h.R (y.typed_beam a h.R h.g.toSafe my)
  refine (h.feasible.burn h.g.toSafe m
    (burn_live h.R ty (live_right (live_src h i)) (live_right (y.live_beam a my)))
    (burn_live h.R ty (A.live_out T i) l)).trans ?_
  refine (h.g.image a h.nh h.R _ y (h.ith i) my d (fun p => m (A.cut.roots T p))).trans ?_
  erw [h.proj i]
  refine add_le_add le_rfl ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   let q5 := Cash.Proof.pre (loss A) 1 Cash.Proof.eps
   have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (loss A)) q4 q6
   have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@loss_nn E P D K I a true n A)
   have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q14 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q14)
   have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14))
   have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
   have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
   have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q14)))
   have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
   have q21 := Grains.Proof.pre_pos _ 1 _ q20 Grains.Proof.eps_pos
   let q22 := Scale.H P.s
   have q23 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q5)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q25 := Cash.Proof.hmul _ _ _ _ _ q8 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q24
   let q26 := Cash.Proof.pre (we a) 1 Cash.Proof.eps
   have q27 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (we a)) q4 q27
   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (@we_nn P (Shape.prod K I) a)
   have q30 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q26)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q30 rfl
   have q32 := Cash.Proof.hmul _ _ _ _ _ q29 (Grains.Proof.pos (⟨3, 0, 0⟩) _ q21 rfl) q31
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q26) rfl
   have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 5) (@Cash.Proof.normAtom ℝ q3 (we a)) q33
   have q35 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨5, 0, 0⟩ q26)
   have q36 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (loss A)) q34 q35
   have q37 := Cash.Proof.normAdd _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q3 (q22⁻¹)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q38 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   let q40 := Cash.Proof.pre q22⁻¹ 1 Cash.Proof.eps
   have q41 := @Cash.Proof.cLeaf ℝ q3 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q39 q41 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q38 q42 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((stamp A).err)) (Cash.Proof.normNeg _ _ _ q37 q43) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q44 (@fines E P D K I a true n A)
   let q46 := Cash.Proof.pre (stamp A).err 1 Cash.Proof.eps
   have q47 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
   let q50 := Cash.Proof.pre q22 1 q46
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q22 1 q5)
   have q53 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.ajs ℝ q3 q51 q52)
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) q30 rfl
   have q55 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q40)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q55 rfl
   let q57 := Cash.Proof.pre q22 1 q26
   let q58 := Cash.Proof.leaf ⟨0, 5, 0⟩ q57
   let q59 := Cash.Proof.pre q22 1 q40
   have q60 := @Cash.Proof.ajs ℝ q3 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
   have q61 := Cash.Proof.mulL _ _ _ _ _ _ q53 (Cash.Proof.mulL _ _ _ _ _ _ q54 q56 q60) (@Cash.Proof.ajs ℝ _ _ _)
   have q62 := Cash.Proof.hmul _ _ _ _ _ q45 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q61
   have q63 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q40)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q66 := @Cash.Proof.ajs ℝ q3 q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q67 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q22) (@Cash.Proof.normAtom ℝ q3 (q22⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) q64 q66
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q59) (@Eq.refl Bool true)
   have q70 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q65
   have q71 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q65 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q65 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q65) q68 q69 q70
   have q72 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q58
   have q73 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q75 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q73 q74
   have q76 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q58) (Cash.Proof.node q52 q51)
   have q77 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q75 q72) q76
   have q78 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q62 (Cash.Proof.heqMul _ _ _ q67 q71) q77
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q26) rfl
   have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (we a)) q79
   have q81 := @Cash.Proof.cLeaf ℝ q3 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 ((stamp A).err)) q81
   have q83 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q30 rfl
   have q87 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (Cash.Proof.leaf ⟨2, 0, 0⟩ q57)
   have q89 := @Cash.Proof.aLeaf ℝ q3 q57 (⟨0, 5, 0⟩) (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   let q90 := Cash.Proof.leaf ⟨0, 3, 0⟩ q57
   have q91 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q90
   have q92 := @Cash.Proof.cLeaf ℝ q3 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q93 := @Cash.Proof.left1 ℝ _ q52 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) Cash.Proof.z q52 q92 (@Cash.Proof.azr ℝ q3 q52)
   have q94 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q90) q52
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q89 q91) q93 q94
   have q99 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q100 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := fun (q1 : ¬2 * we a ≤ (stamp A).err) => have q84 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q80 q82 q83) (Cash.Proof.negLE _ _ _ q1) :); have q88 := (Cash.Proof.hmul _ _ _ _ _ q84
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ q21 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q85 q86 q87) :); have q96 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q78 q88 q95 :);
     have q97 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q32 q96 (@Cash.Proof.right0 ℝ _ _ q52 _ _ _ (@Cash.Proof.right1 ℝ _ _ q90 _ _ _ (@Cash.Proof.cLeaf ℝ _ q57 _ _ (@Eq.refl Bool true)) q74)
     (@Cash.Proof.aj ℝ _ _ q52)) :); have q98 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q25 q97 (@Cash.Proof.right1 ℝ _ _ q52 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q74) :);
     have q101 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q98 q99 q100 :); (Cash.Proof.hfalse q101 :)
   exact Classical.byContradiction q102)

lemma image_abs (h : A.Fit T) {i j} (n : i ≠ j) :
    (A.post T).Absorbs (A.tag i) (A.tag j) :=
  fun _ m => h.cable i (A.x.nth j) (h.ith j) (A.x.nth_dis n) (A.live_out T j) m

lemma sound {B : D.Press a img n} (h : B.Fit T) : B.cut.Sound T where
  toFeasible := h.feasible
  linear x m := by
    obtain ⟨i,rfl⟩ := B.mem_iff.mp m; exact h.linear i
  absorb := by
    intro t _ x y mx my n
    obtain ⟨i,e⟩ := B.mem_iff.mp mx
    have z : B.port = t := by
      have k : (Catalog.Slot.key B.port : P.W.Slot) = .key t := congrArg Ticket.slot e
      injection k
    subst t
    obtain ⟨j,f⟩ := B.mem_iff.mp my
    cases Tag.ticket_injective e
    cases Tag.ticket_injective f
    have r : i ≠ j := by rintro rfl; exact n rfl
    cases img
    · exact h.kernel_abs r
    · exact h.image_abs r
  stable π f _ := B.stable π f
  swaps := by
    intro s x y mx my _
    obtain ⟨i,e⟩ := B.mem_iff.mp mx
    have z : (Catalog.Slot.key B.port : P.W.Slot) = s := congrArg Ticket.slot e
    subst s
    obtain ⟨j,f⟩ := B.mem_iff.mp my
    cases Tag.ticket_injective e
    cases Tag.ticket_injective f
    exact h.swap i j

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
