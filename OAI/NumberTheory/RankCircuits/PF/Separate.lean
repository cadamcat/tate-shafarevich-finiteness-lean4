-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.PF.Germ

/-!
# Separation

Linearize the germ using an invariant mean. Realize that value
on cold representatives by a positive expectation, and find a
positive expectation witnessing the warm comparison as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]
 [NumberField K]

structure Moment (S : Scene) (K : Type) [Field K] [NumberField K] where
  H : Bag S K →+ ℝ
  scale (x : Bag S K) (r : Factor) : H (x.scale r) = H x
  diff (x y : Bag S K) {b : ℝ}
    (h : ∀ p : (cold K).Rep S 0, (cold K).profile p x - (cold K).profile p y ≤ b) :
    H x - H y ≤ b
  compare (s : Finset (FinPlace K)) (y : Bag S K) (z : Place K → Bag S K) {b : ℝ}
    (h : ∀ p : Sky S K, ∑ w ∈ spots s, (report p w y - report p w (z w)) ≤ b) :
    ∑ w ∈ spots s, (H y - H ((z w).returned w)) ≤ b

namespace Atlas
variable [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] (M : Atlas S)

def changeBy (y x : Bag S K) := M.germ (x+y) - M.germ x

lemma bounded_change (y : Bag S K) : Mean.Bounded (M.changeBy y) := by
  obtain ⟨b,hb⟩ := Air.bounded y .base
  refine ⟨b,fun x => abs_sub_le_iff.mpr
    ⟨M.germ_diff _ _ (fun p => ?_),M.germ_diff _ _ (fun p => ?_)⟩⟩
    <;> rw [map_add] <;> (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _
                             let q2 := Air.profile (cold K) p
                             let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q4 := And.right (@Cash.Rules.abs_rule ℝ q3 (DFunLike.coe q2 y))
                             have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (DFunLike.coe q2 y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (DFunLike.coe q2 y)) q5
                             have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |DFunLike.coe q2 y| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe q2 y) 1 Cash.Proof.eps))
                             have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|DFunLike.coe q2 y|)) q6 q7
                             have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left q4)
                             have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q10
                             have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (DFunLike.coe q2 x)) (@Cash.Proof.normAtom ℝ q3 (DFunLike.coe q2 y)) (@Cash.Proof.ajs ℝ _ _ _)
                             have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (DFunLike.coe q2 x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (DFunLike.coe q2 x)) q13
                             have q15 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe q2 y) 1 Cash.Proof.eps))
                             have q16 := Cash.Proof.normSub _ _ _ _ _ q12 q14 (Cash.Proof.left1 _ _ _ _ _ q13 q15)
                             have q17 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe q2 y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                             have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre |DFunLike.coe q2 y| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|DFunLike.coe q2 y|)) q19
                             have q21 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |DFunLike.coe q2 y| 1 Cash.Proof.eps))
                             have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q20 q21
                             have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (hb p)
                             have q26 := fun (q1 : ¬DFunLike.coe q2 x + DFunLike.coe q2 y - DFunLike.coe q2 x ≤ b) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q11 q17)
                               (@Cash.Proof.negLE ℝ _ _ b q1) :); have q24 := (Cash.Proof.hadd _ _ _ _ _ q18 q23 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                               (@Cash.Proof.aj ℝ _ _ _)) :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q24 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q19 (@Cash.Proof.azl ℝ _ _)) :);
                               (Cash.Proof.hfalse q25 :)
                             exact Classical.byContradiction q26)
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _
                             let q2 := DFunLike.coe (Air.profile (cold K) p) x
                             let q3 := DFunLike.coe (Air.profile (cold K) p) y
                             let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q5 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q5
                             have q7 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q8 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |q3| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q3|)) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                             have q10 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q3))
                             have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (And.left q10)
                             have q12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.ajs ℝ _ _ _)
                             have q13 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := Cash.Proof.both _ _ _ _ _ _ _ q5 q13 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                             have q15 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                             have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q12 q14) (Cash.Proof.right1 _ _ _ _ _ q13 q15)
                             have q17 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q17
                             have q19 := Cash.Proof.normSub _ _ _ _ _ q16 q18 (@Cash.Proof.aj ℝ _ _ _)
                             have q21 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre |q3| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q3|)) q21
                             have q23 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q3| 1 Cash.Proof.eps))
                             have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q22 q23
                             have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (hb p)
                             have q28 := fun (q1 : ¬q2 - (q2 + q3) ≤ b) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (@Cash.Proof.negLE ℝ _ _ b q1) :); have q26 := (Cash.Proof.hadd _ _ _ _ _ q20 q25
                               (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                               have q27 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q26 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q5 q21 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q27 :)
                             exact Classical.byContradiction q28))


include M in
lemma moment : Nonempty (Moment S K) := by
  obtain ⟨E,hE⟩ := Mean.invariant (I := Bag S K)
  let H : Bag S K →+ ℝ := {
    toFun y := E.avg (M.changeBy y)
    map_zero' := by
      rw [show M.changeBy (0 : Bag S K) = fun _ => 0 from funext fun x => by simp [changeBy], E.const]
    map_add' := by
      intro y z
      rw [← hE _ (M.bounded_change z) y,← E.add]
      congr 1
      funext x
      simp only [changeBy,← add_assoc]; ring }
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x r
    exact congrArg E.avg (funext fun y => by rw [changeBy,changeBy,M.germ_scale])
  · intro x y b h
    change E.avg _ - E.avg _ ≤ _
    rw [← E.sub]
    refine E.le_const ((M.bounded_change x).sub (M.bounded_change y)) (fun z => ?_)
    rw [changeBy,changeBy,sub_sub_sub_cancel_right]
    refine M.germ_diff _ _ fun p => ?_
    rw [map_add,map_add,add_sub_add_left_eq_sub]
    exact h p
  · intro s y z b h
    simp only [H,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← E.sub]
    rw [← E.sum]
    refine E.le_const (Mean.Bounded.sum (fun _ _ => (M.bounded_change _).sub (M.bounded_change _)))
      (fun x => ?_)
    simpa only [changeBy,sub_sub_sub_cancel_right] using M.germ_warm x y s z h

end Atlas


namespace Moment
variable (m : Moment S K)

lemma base_mean :
    ∃ E : Mean ((cold K).Rep S 0),
      ∀ x, E.avg (fun p => (cold K).profile p x) = m.H x := by
  let val (x : Bag S K) p := (cold K).profile (S:=S) (c:=0) p x
  let test x y p := val x p - val y p - (m.H x - m.H y)
  obtain ⟨E,hE⟩ := Mean.exists_by_tests (fun f => ∃ x y, f = test x y)
    ⟨0,0,by ext; simp [test]⟩
    (by
      rintro _ _ ⟨x,y,rfl⟩ ⟨u,v,rfl⟩
      refine ⟨x+u,y+v,?_⟩
      funext p
      simp only [test,val,map_add,Pi.add_apply]; ring)
    (by
      rintro _ ⟨x,y,rfl⟩ b hb
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (DFunLike.coe m.H y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (DFunLike.coe m.H y)) q3
       have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe m.H x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe m.H y) 1 Cash.Proof.eps))
       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (DFunLike.coe m.H x)) q4 q5
       have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe m.H y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
         (Cash.Proof.pre (DFunLike.coe m.H x) 1 Cash.Proof.eps)))
       have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q6 q7
       have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (DFunLike.coe m.H y) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (DFunLike.coe m.H x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
       have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
       have q13 := Cash.Proof.normSub _ _ _ _ _ q8 (Cash.Proof.normNeg _ _ _ q6 q11) (Cash.Proof.left0 _ _ _ _ _ q11 q12)
       have q16 := fun (q14 : Air.Rep (cold K) S 0) => Iff.mp (@sub_le_iff_le_add ℝ _ _ (@covariant_swap_add_of_covariant_add ℝ _ _ (@IsOrderedAddMonoid.toAddLeftMono ℝ _ _ Real.instIsOrderedAddMonoid)) _ b _) (hb q14)
       have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (@diff _ _ _ qi2 m _ _ _ q16)
       have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q18
       have q20 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
       have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q19 q20
       have q24 := fun (q1 : ¬0 ≤ b) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q17 q22 q18) :)
       exact Classical.byContradiction q24))
  have h x y : m.H x - m.H y ≤ E.avg (val x) - E.avg (val y) := by
    have hv (x) : Mean.Bounded (val x) := Air.bounded x .base
    have g := hE _ ⟨x,y,rfl⟩ (((hv x).sub (hv y)).sub (.const _))
    unfold test at g
    rwa [E.sub,E.sub,E.const,sub_nonneg] at g
  refine ⟨E, fun x => ?_⟩
  have a := h 0 x
  have b := h x 0
  simp only [val,map_zero,E.const] at a b
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := E.avg fun p => DFunLike.coe (Air.profile (cold K) p) x
   let q3 := DFunLike.coe m.H x
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.azl ℝ _ _)) q6
   have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q8
   have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 q10
   have q12 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q7 q12) a
   have q16 := fun (q14 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q3 q2 _ _ _ (@Cash.Proof.normAtom ℝ _ q3) q9 (@Cash.Proof.aj ℝ _ _ _)) q14
   have q18 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q18
   have q20 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q19 q20
   have q22 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q21 q17
   have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q18
   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q24 q20
   have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 b
   have q27 := Cash.Proof.heq _ _ q13 q26 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
   have q29 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
   have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q32 := Cash.Proof.heqMul _ _ _ q27 (Cash.Proof.mulL _ _ _ _ _ _ q28 q30 q31)
   have q34 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)))) => have q33 := (Cash.Proof.hadd _ _ _ _ _ q23 q32
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q33 :)
   have q37 := fun (q1 : ¬q2 = q3) => have q35 := (Or.resolve_left (Or.imp q16 q22 (Cash.Proof.neCases _ _ _ q1)) q34 :); have q36 := (Cash.Proof.hadd _ _ _ _ _ q13 q35 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18 (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q36 :)
   exact Classical.byContradiction q37)


def test (s : Finset (FinPlace K)) (y : Bag S K) (z : Place K → Bag S K)
    (p : Sky S K) :=
  ∑ w ∈ spots s, ((report p w y - report p w (z w)) -
    (m.H y - m.H ((z w).returned w)))

lemma test_mono {s t : Finset (FinPlace K)} (h : s ⊆ t) (y : Bag S K) (z : Place K → Bag S K) :
    ∃ z', m.test s y z = m.test t y z' := by
  classical
  refine ⟨fun w => if w ∈ spots s then z w else y, ?_⟩
  have hs : spots s ⊆ spots t := by
    rintro (_|v)
    · simp
    · simp only [spots_fin]; exact (h ·)
  funext p
  simp only [test]
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · exact Finset.sum_congr rfl fun w hw => by rw [if_pos hw]
  · intro w _ hw
    rw [if_neg hw]
    cases w
    · simp at hw
    · simp [Bag.returned,compRate,Bag.zero_pay]

lemma test_sup (s y z) (b : ℝ) (h : ∀ p, m.test s y z p ≤ b) : 0 ≤ b := by
  simp only [test] at h
  have e := m.compare s y z (fun p => sub_le_iff_le_add.mp (by
    rw [← Finset.sum_sub_distrib]; exact h p))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @Cash.Proof.normAtom ℝ q2 (∑ w ∈ spots s, (DFunLike.coe m.H y - DFunLike.coe m.H (Bag.returned w (z w))))
   have q4 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (∑ w ∈ spots s, (DFunLike.coe m.H y - DFunLike.coe m.H (Bag.returned w (z w)))) 1 Cash.Proof.eps))
   have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q3 q4
   have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (∑ w ∈ spots s, (DFunLike.coe m.H y - DFunLike.coe m.H (Bag.returned w (z w)))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
   have q8 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q3 q6) (Cash.Proof.left0 _ _ _ _ _ q6 q7)
   have q9 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q8 e
   have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q10
   have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
   have q16 := fun (q1 : ¬0 ≤ b) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q9 q14 q10) :)
   exact Classical.byContradiction q16)



lemma test_bounded (s y z) : Mean.Bounded (m.test s y z) := by
  have h (w : Place K) x : Mean.Bounded (fun p : Sky S K => report p w x) :=
    (Air.bounded x (.place w zero_lt_one)).comp (fun p : Sky S K => p w)
  unfold test
  exact Mean.Bounded.sum fun w _ => ((h w _).sub (h w _)).sub (.const _)

lemma sky_nonneg : ∃ E : Mean (Sky S K), ∀ s y z, 0 ≤ E.avg (m.test s y z) := by
  classical
  obtain ⟨E,hE⟩ := Mean.exists_by_tests (fun f => ∃ s y z, f = m.test s y z)
    ⟨∅,0,fun _ => 0, by funext; simp [test,Bag.returned,Bag.pay_empty]⟩
    (by
      rintro _ _ ⟨s,y,z,rfl⟩ ⟨t,u,v,rfl⟩
      obtain ⟨z',hz⟩ := m.test_mono (show s ⊆ s ∪ t from Finset.subset_union_left) y z
      obtain ⟨v',hv⟩ := m.test_mono (show t ⊆ s ∪ t from Finset.subset_union_right) u v
      rw [hz,hv]
      refine ⟨s ∪ t,y+u,z'+v',?_⟩
      funext p
      simp only [test,Pi.add_apply,map_add,Bag.returned,Bag.pay_add,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by rintro _ ⟨s,y,z,rfl⟩; exact m.test_sup s y z)
  exact ⟨E,fun s y z => hE _ ⟨_,_,_,rfl⟩ (m.test_bounded s y z)⟩


def paid (E : Mean (Sky S K)) (w : Place K) (x : Bag S K) :=
  E.avg (fun p => report p w x)

lemma seek : ∃ E : Mean (Sky S K),
    (∀ w x, paid E w x ≤ m.H (x.returned w)) ∧
    (∀ y s, 0 ≤ ∑ w ∈ spots s, (paid E w y - m.H y)) := by
  classical
  obtain ⟨E,hE⟩ := m.sky_nonneg
  refine ⟨E, fun w x => ?_, fun y s => ?_⟩
  · obtain ⟨s,hs⟩ : ∃ s, w ∈ spots s := by
      cases w
      case arch => exact ⟨∅,by simp⟩
      case fin v => exact ⟨{v},by simp⟩
    let z u := if u = w then x else 0
    have h : m.test s 0 z = fun p => m.H (x.returned w) - report p w x := by
      funext p
      unfold test
      rw [Finset.sum_eq_single_of_mem w hs]
      · simp only [z,if_true,map_zero]; ring
      · intro u _ hu
        simp [z,hu,Bag.returned,Bag.pay_empty]
    have g := hE s 0 z
    rwa [h,E.sub,E.const,sub_nonneg] at g
  · have g := hE s y (fun _ => 0)
    unfold test at g
    simp only [Bag.returned,Bag.pay_empty,map_zero,sub_zero] at g
    simpa only [paid,E.sum,E.sub,E.const] using g


include m in
lemma formula : Nonempty (Formula S K) := by
  obtain ⟨D,hD⟩ := m.base_mean
  obtain ⟨E,hE,pf⟩ := m.seek
  let W (w : Place K) := E.map (fun p => p w)
  let M : Means S K := ⟨arch0 K,D,fun v => W (.fin v),fun σ => W (.arch σ)⟩
  have c u : M.c u = m.H {u} := by
    rw [← hD]
    simp only [Air.profile_one]
    rfl
  have f u v : M.f u v = paid E (.fin v) {u} := by
    simp only [paid,report,Air.profile_one]
    rfl
  have a u σ : M.a u σ = paid E (.arch σ) {u} := by
    simp only [paid,report,Air.profile_one]
    rfl
  refine ⟨M,fun u v => ?_,fun u σ => ?_,fun u s => ?_, fun u r hr => ?_⟩
  · rw [f,c]
    simpa only [Bag.returned,compRate,Bag.zero_pay] using hE (.fin v) {u}
  · rw [a,c]
    simpa only [Bag.returned,compRate,Bag.pay,id_eq,Multiset.map_singleton] using hE (.arch σ) {u}
  · have h := pf {u} s
    rw [sum_spots] at h
    simp only [Finset.sum_sub_distrib] at h
    simp only [f,c,a,Finset.sum_sub_distrib]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := ∑ x ∈ s, DFunLike.coe m.H {u}
     let q3 := ∑ x ∈ s, paid E (Place.fin x) {u}
     let q4 := ∑ x, paid E (Place.arch x) {u}
     let q5 := ∑ x : Arch K, DFunLike.coe m.H {u}
     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := Cash.Proof.pre q5 (nat_lit 1) Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q8
     let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q9 (@Cash.Proof.ajs ℝ q6 q11 q12)
     let q14 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q15 := @Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q15
     let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q16 (@Cash.Proof.ajs ℝ q6 q18 q19)
     have q21 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q19 q12) (Cash.Proof.node q11 q18)
     have q22 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q12 q19) (@Cash.Proof.aj ℝ q6 q11 q18) q21
     have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ q6 _ _ _ _ _ q13 q20 q22) q23 (@Cash.Proof.azr ℝ _ _)
     have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 h
     have q26 := @Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     have q28 := @Cash.Proof.normNeg ℝ _ q3 q18 q27 (@Cash.Proof.normAtom ℝ q6 q3) q26
     let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q28 (@Cash.Proof.aj ℝ q6 q29 q27)
     have q31 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q32 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q33 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7
     let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q35 := @Cash.Proof.both ℝ _ q12 q11 q33 q34 Cash.Proof.z Cash.Proof.z Cash.Proof.z q31 q32 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q36 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q29 q33) (Cash.Proof.node q34 q27)
     have q37 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q29 q33) (@Cash.Proof.ajs ℝ q6 q27 q34) q36
     have q38 := Cash.Proof.normSub _ _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q13 q35) q37
     have q41 := fun (q1 : ¬q2 - q3 ≤ q4 - q5) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q40 := (Cash.Proof.hadd _ _ _ _ _ q25 q39 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.both ℝ _ q19 q12 q29 q33 _ _ _ (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) q31 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q11 q18 q34 q27 _ _ _ q32 q26 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q40 :)
     exact Classical.byContradiction q41)
  · rw [c,c]
    simpa only [Bag.scale,Multiset.map_singleton] using m.scale {u} ⟨r,hr⟩

end Moment
end OAI.NumberTheory.RankCircuits.PF
