-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Cold

import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Presentation

/-!
# Stage of HX objects at standard-part precision

Only admit objects of bounded dimension. Read length by standard part.
Use HX maps as generating wires for this Stage. We don't claim that every
Stage map lifts to an HX map.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ}
variable {X Y : C.Obj}

public theorem le_here (U V : X.Sub) : U ⊆[here] V ↔ U.leak V ≺ 1 := by
  rw [Obj.Sub.leAt_iff_vanish]
  simp [here, Obs.Vanish]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Obj.Sub.leak U V
   let q4 := Scale.R.val q3
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q17 := fun (q15 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q15)
   have q18 := Tropic.Step.cmp_link q7 (Scale.v G) 2 q8 (@Scale.R.mod G 2) q17
   let q19 := Tropic.Step.two q7
   let q20 := Tropic.Step.cost q7 2
   have q21 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4) fun h => q8) (Tropic.fork q7 2 (fun h => q20) fun h => 2) }) 1 q8 7 rfl rfl
   have q22 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q21)
   have q26 := fun (q24 : Tropic.Good q7 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q24)
   have q27 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4) fun h => q8) (Tropic.fork q7 2 (fun h => q20) fun h => 2) }) 2 q20 7 rfl rfl
   have q28 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4) fun h => q8) (Tropic.fork q7 2 (fun h => q20) fun h => 2) }) 3 2 7 rfl rfl
   have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 _ _ _ q28 q8 _ q21 1 2 (Tropic.Op.castRow q7 2))
   have q32 := Tropic.Lin.ofZero q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4) fun h => q8) (Tropic.fork q7 2 (fun h => q20) fun h => 2) }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 7 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2)))) q31
   have q34 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2)
   have q36 := fun (q30 : ¬Tropic.Cmp q7 q19 2 q8) => have q33 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q30) 2 :);
     (Tropic.Lin.finish _ _ _ _ true _ q28 _ (Tropic.Lin.plus _ _ _ _ _ q32 _ q33) 0 (@Tropic.checked q7 _ _ 7 rfl rfl) q34 :)
   have q37 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ q21 (Classical.byContradiction q36) q17 (Tropic.Mag.rootMark q7 q19)
   have q42 := fun (q23 : ¬Tropic.Cmp q7 q19 q20 q8) => have q29 := (Tropic.Mag.weak _ _ _ q19 _ _ q27 _ _ q28 (Tropic.Step.cost_ub _ _ q23) q26 (Tropic.Mag.rootMark q7 q19) :); have q38 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q19 _ q22) _ (Tropic.Mag.plus _ _ _ _ q29 _ q37) :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 2 q20 7 rfl rfl) _ q38 (@Tropic.checked q7 _ _ 7 rfl rfl) :);
     have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q19 _ (Tropic.Mag.ofOne _ _ _ q21)) _ (Tropic.Mag.marked _ _ _ _ _ q27 q39) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _
     (@Tropic.spot_intro q7 _ 2 q20 7 rfl rfl) q23 q18 _ q40 (@Tropic.checked q7 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :)
   have q43 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 2 q20 7 rfl rfl) _ _ q21 (Classical.byContradiction q42) q26 (Tropic.Mag.rootMark q7 q19)
   have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q22) _ q43
   have q45 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 2 _ 7 rfl rfl) _ q44 (@Tropic.checked q7 _ _ 7 rfl rfl)
   have q46 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4) fun h => q8) (Tropic.fork q7 2 (fun h => q20) fun h => 2) }) 0 q4 7 rfl rfl
   have q49 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4) fun h => q8) (Tropic.fork q7 2 (fun h => q20) fun h => 2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
   have q66 := fun (q1 : ¬(Much 2 q4 1 ↔ Much 2 q3 1)) => have q51 := (fun (q10 : ¬Grow 2 1 q4) => have q13 := (fun (q11 : ¬Grow 2 1 q3) => q1 (@Tropic.Op.iffPos _ _ q10 (@Iff.mpr _ _ (Iff.refl (¬Grow 2 1 q3)) q11)) :);
     have q14 := (@Iff.mp _ (Tropic.Cmp q7 2 q8 q4) (@RTrop.grow G 2 1 q3) (Classical.byContradiction q13) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q46 q14 q18 q45 :); have q48 := (@Iff.mp _ (¬Tropic.Cmp q7 q19 q8 q4)
     (@Iff.refl _) q10 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q21 q48 (Tropic.Step.cmp_link _ _ _ _ q14 q18) _ q47 q49 :); (Tropic.Mag.finish _ _ q50 :) :); have q53 := (fun (q9 : ¬¬Grow 2 1 q3) =>
     have q52 := (Tropic.Op.iffNeg (Much 2 q4 1) (Much 2 q3 1) q51 q9 :); (q1 q52 :) :); have q55 := (fun (q5 : Tropic.Cmp q7 2 q8 q4) => Iff.mp (Iff.refl (¬Grow 2 1 q3)) (Classical.byContradiction q53) (@Iff.mpr _ _
     (@RTrop.grow G 2 1 q3) q5) :); have q62 := (fun (q56 : ¬Tropic.Cmp q7 q19 q8 q4) => have q59 := (fun (q57 : ¬Grow 2 1 q3) => q1 (@Tropic.Op.iffPos _ _ (@Iff.mpr _ _ (@Iff.refl _) q56) (@Iff.mpr _ _ (Iff.refl (¬Grow 2 1 q3)) q57)) :);
     have q60 := (@Iff.mp _ (Tropic.Cmp q7 2 q8 q4) (@RTrop.grow G 2 1 q3) (Classical.byContradiction q59) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q21 (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q56))
     (Tropic.Step.cmp_link _ _ _ _ q60 q18) _ (@Tropic.Mag.weak q7 _ q19 _ q8 _ q21 q4 _ q46 q60 q18 q45) q49 :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q18 :);
     have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q46 (Classical.byContradiction q62) q18 (Tropic.Mag.twoMark q7 2) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q21 q55 q63 _ q64 q49 :); (Tropic.Mag.finish _ _ q65 :)
   exact Classical.byContradiction q66)

namespace Realize

@[expose] public def sg (U : X.Sub) : AddSubgroup (X.El here) where
  carrier := {x | x ∈ₕ U}
  zero_mem' := U.zero_mem
  add_mem' := U.add_mem
  neg_mem' := U.neg_mem

def arrow (f : X ⟶ₕ Y) : X.El here →+ Y.El here where
  toFun := f.apply
  map_zero' := by simp
  map_add' := f.apply_add

@[simp] public theorem mem_sg (u : X.El here) (U) : u ∈ sg U ↔ u ∈ₕ U := Iff.rfl

@[simp] theorem arrow_apply (f : X ⟶ₕ Y) (u) : arrow f u = f u := rfl

theorem sg_bot : sg (⊥ : X.Sub) = ⊥ := by ext; simp

theorem sg_inf (U V : X.Sub) : sg (U ⊓ V) = sg U ⊓ sg V := by ext; simp

theorem sg_sup (U V : X.Sub) : sg (U ⊔ V) = sg U ⊔ sg V := by
  ext; simp [AddSubgroup.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem sg_image (f : X ⟶ₕ Y) (U) : sg (f.image U) = (sg U).map (arrow f) := by
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]

theorem sg_ker (f : X ⟶ₕ Y) : sg f.ker = (arrow f).ker := by ext; simp

structure Tag (C : HX G κ) : Type 2 where
  X : C.Obj
  bound : X.dim ≼ 1

abbrev carrier (i : Tag C) := i.X.El here

def wt (i : Tag C) (A : AddSubgroup (carrier i)) : ℝ :=
  sts (Function.invFun sg A).dim

def wire (i j : Tag C) : AddSubgroup (carrier i →+ carrier j) where
  carrier := Set.range arrow
  zero_mem' := ⟨0, by ext; simp⟩
  add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f+g, by ext; simp⟩
  neg_mem' := by rintro _ ⟨f, rfl⟩; exact ⟨-f, by ext; simp⟩

theorem finite (i : Tag C) (U : i.X.Sub) : U.dim ≼ 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Tropic.Op.sub q5 (Obj.Sub.dim U) (Obj.dim i.X)
   let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Obj.Sub.dim U) (Tropic.fork q5 2 (fun h => Obj.dim i.X) fun h => q10) }
   have q12 := Tropic.spot_intro q5 q11 2 (Obj.dim i.X) 7 rfl rfl
   have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 (Obj.Sub.dim U) (Obj.dim i.X)) (@Obj.Sub.dim_le G κ C i.X U)
   have q14 := Tropic.Lin.ofGood _ _ _ (Obj.Sub.dim U) _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
   let q19 := Tropic.Step.two q5
   have q27 := Tropic.spot_intro q5 q11 1 (Obj.Sub.dim U) 7 rfl rfl
   have q29 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q31 := fun (q1 : ¬Grow 2 (Obj.Sub.dim U) 1) => have q21 := (fun (q17 : Tropic.Good q5 true true (Obj.Sub.dim U)) => have q18 := (Tropic.Step.sign_zero q5 (Obj.Sub.dim U) (@Obj.Sub.dim_nonneg G κ C i.X U) q17 :);
     (Tropic.Step.cmp_z q5 q19 (Obj.Sub.dim U) q6 q1 q18 :) :); have q23 := (fun (q9 : ¬Tropic.Promo q5 true (Obj.Sub.dim U) (Obj.dim i.X)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ _ _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q15 :); (Tropic.Lin.finish q5 q11 true (Obj.Sub.dim U) true
     (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q21 :) :);
     have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :); have q25 := (Tropic.Step.cmp_link _ q19 _ _ q24 (Tropic.Step.cmp_z q5 q19 (Obj.Sub.dim U) q6 q1) :); have q26 := (Tropic.Mag.weak _ _ _ q19 _ _ q12 _ _
     (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (@Tag.bound G κ C i) q25 (Tropic.Mag.rootMark q5 q19) :); have q28 := (Tropic.Mag.weak _ _ _ q19 _ _ q27 _ _ q12 q24 (Tropic.Step.cmp_z q5 q19 (Obj.Sub.dim U) q6 q1)
     (Tropic.Mag.rootMark q5 q19) :); have q30 := (Tropic.Mag.forceOut _ _ _ q19 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ q27 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q26 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

theorem dim_le {U V : X.Sub} (h : sg U ≤ sg V) : U.dim ≤ₐ[2] V.dim := by
  have h := (le_here U V).mp h
  unfold Obj.Sub.leak at h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Obj.Sub.dim U - Obj.Sub.dim V
   let q7 := max q6 0
   let q8 := Tropic.Step.zero q5
   let q9 := Tropic.Op.sub q5 q7 q8
   let q10 := Obj.Sub.dim U - Obj.Sub.dim (U ⊓ V)
   have q11 := Tropic.Op.subRow q5 (Obj.Sub.dim U) (Obj.Sub.dim V)
   let q12 := Tropic.Step.one q5
   let q13 := Tropic.Op.sub q5 (Obj.Sub.dim (U ⊓ V)) (Obj.Sub.dim V)
   let q14 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q12) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => q9) fun h => q6))) (Tropic.fork q5 7
     (Tropic.fork q5 5 (fun h => Obj.Sub.dim V) (Tropic.fork q5 6 (fun h => Obj.Sub.dim U) fun h => Tropic.Op.sub q5 q7 q6)) (Tropic.fork q5 8 (fun h => q8) (Tropic.fork q5 9 (fun h => q13) fun h => Obj.Sub.dim (U ⊓ V)))) }
   have q15 := Tropic.spot_intro q5 q14 5 (Obj.Sub.dim V) 21 rfl rfl
   have q16 := Tropic.spot_intro q5 q14 6 (Obj.Sub.dim U) 21 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q6 21 rfl rfl) _ _ q15 _ _ q16 q11
   have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q14 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q9 _ (@Tropic.spot_intro q5 q14 3 q9 21 rfl rfl) q8 _ (@Tropic.spot_intro q5 q14 8 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl)
     (@Tropic.Op.subRow q5 q7 q8))) _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 9 q13 21 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 q14 10 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.radd q5 q14 q10 _ (@Tropic.spot_intro q5 q14 0 q10 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 10 _ 21 rfl rfl) _ _ q16 (@Tropic.Op.subRow q5 _ _)))
   have q21 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q8)
   have q23 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q14 8 q8 21 rfl rfl) q22
   have q24 := Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 21 8)) q23
   let q27 := Tropic.Step.two q5
   have q28 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q9 _ (@Tropic.spot_intro q5 q14 3 q9 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q14 8 q8 21 rfl rfl) q7 _
     (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) (@Tropic.Op.subRow q5 q7 q8)))
   have q29 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q14 8 q8 21 rfl rfl) rfl
   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q27 q12 q10) (@Iff.refl _) h
   have q42 := Tropic.Op.leSub q5 (Obj.Sub.dim (U ⊓ V)) (Obj.Sub.dim V)
   have q43 := @inf_le_right (Obj.Sub X) Obj.Sub.instLattice.toSemilatticeInf U V
   have q44 := @Iff.mp _ (Tropic.Good q5 true true q13) q42 (Obj.Sub.dim_mono q43)
   have q45 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q14 9 q13 21 rfl rfl) q44
   have q59 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q61 := fun (q1 : ¬AlmostLE 2 (Obj.Sub.dim U) (Obj.Sub.dim V)) => have q33 := (fun (q32 : ¬Tropic.Cmp q5 q27 q12 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33)
     (Tropic.Step.cmp_z _ _ _ _ q34) :); have q37 := (fun (q26 : ¬Tropic.Cmp q5 q27 q7 q9) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 3 q9 21 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 21 8)) q29 (Tropic.Pack.spot (Nat.pow 21 3)) q30 :); (Tropic.Lin.finish q5 q14 false q7 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
     (Nat.pow 21 3)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q5 q14 _ 21 rfl rfl) q35 :) :); have q39 := (fun (q25 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) q35 (Tropic.Op.maxComp q5 q6 q8 q25) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (@Tropic.spot_intro q5 q14 7 _ 21 rfl rfl) q40 :); have q52 := (fun (q49 : Tropic.Good q5 true true q9) => have q50 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q49 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) q35 q50 :) :); have q54 := (fun (q3 : ¬Tropic.Promo q5 true q9 q10) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 21 rfl rfl) q3 :);
     have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 7))) q41 _ q47 :); (Tropic.Lin.finish q5 q14 true q9 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q5 _ 3 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
     (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q48) 0
     (@Tropic.checked q5 q14 _ 21 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 :);
     have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rootMark q5 q27) :);
     have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q5 q14 q27 _ (@Tropic.Mag.weak q5 q14 q27 q27 q7 _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 3 q9 21 rfl rfl)
     (Classical.byContradiction q37) q35 (Tropic.Mag.rootMark q5 q27)) _ (@Tropic.Mag.weak q5 q14 q27 q27 q9 _ (Tropic.spot_intro q5 q14 3 q9 21 rfl rfl) q10 _ (Tropic.spot_intro q5 q14 0 q10 21 rfl rfl) q55 q56
     (Tropic.Mag.rootMark q5 q27))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q12 21 rfl rfl) q34 (Tropic.Step.cmp_link _ q27 _ _ q55 q56) _ q58 q59 :);
     (Tropic.Mag.finish _ _ q60 :)
   exact Classical.byContradiction q61)

theorem st (i : Tag C) (U : i.X.Sub) : HasSt U.dim (wt i (sg U)) := by
  have e : sg (Function.invFun sg (sg U)) = sg U := Function.invFun_eq ⟨U, rfl⟩
  have h : HasSt (Function.invFun sg (sg U)).dim (wt i (sg U)) := has_sts (finite i _)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
   let q5 := Tropic.Step.two q4
   let q6 : (Scale.R G) := EmbedStd.up (wt i (sg U))
   let q7 := Obj.Sub.dim U - q6
   have q8 := @bot_nonempty (Obj.Sub i.X) Obj.Sub.instBot
   let q9 := Obj.Sub.dim (Function.invFun sg (sg U))
   let q10 := q9 - q6
   let q11 := Tropic.Step.one q4
   let q12 := Obj.Sub.dim U - q9
   let q13 := max q12 0
   let q14 := Tropic.Op.sub q4 q13 q12
   let q15 := max (q9 - Obj.Sub.dim U) 0
   let q16 := Tropic.Step.zero q4
   let q17 := Tropic.Op.sub q4 q13 q16
   let q18 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q11) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q6) fun h =>
                                      Obj.Sub.dim U) (Tropic.fork q4 5 (fun h => q12) fun h => q9))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => q14) (Tropic.fork q4 8 (fun h => q13) fun h => q9 - Obj.Sub.dim U)) (Tropic.fork q4 11
     (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 q15 (q9 - Obj.Sub.dim U)) fun h => q15) (Tropic.fork q4 12 (fun h => q17) fun h => q16))) }
   have q19 := Tropic.spot_intro q4 q18 4 (Obj.Sub.dim U) 21 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q18 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q6 21 rfl rfl) _ _ q19 (Tropic.Op.subRow q4 (Obj.Sub.dim U) q6)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q18 5 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 q9 21 rfl rfl) _ _ q19 (Tropic.Op.subRow q4 (Obj.Sub.dim U) q9)
   have q22 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q18 7 q14 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 8 q13 21 rfl rfl) (Tropic.Op.subRow q4 q13 q12)
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q10 _ (@Tropic.spot_intro q4 q18 0 q10 21 rfl rfl) q6 _ (Tropic.spot_intro q4 q18 3 q6 21 rfl rfl) q9 _
     (Tropic.spot_intro q4 q18 6 q9 21 rfl rfl) (@Tropic.Op.subRow q4 q9 q6)))
   have q25 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
   have q29 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 q10) (@Iff.refl _) h
   have q31 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 q13) (@Iff.refl _) (dim_le (Eq.ge e))
   have q34 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 9 _ 21 rfl rfl) _ _ q19 q9 _ (Tropic.spot_intro q4 q18 6 q9 21 rfl rfl) (@Tropic.Op.subRow q4 q9 _)) _ (@Tropic.Lin.rzNeg q4 q18 _
     (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 9 _ 21 rfl rfl) q15 _ (Tropic.spot_intro q4 q18 11 q15 21 rfl rfl) (@Tropic.Op.subRow q4 q15 _)))
   have q42 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rzNeg q4 q18 _ q23) _ (@Tropic.Lin.radd q4 q18 q17 _ (@Tropic.spot_intro q4 q18 12 q17 21 rfl rfl) q16 _
     (@Tropic.spot_intro q4 q18 13 q16 21 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 8 q13 21 rfl rfl) (@Tropic.Op.subRow q4 q13 q16)))
   have q43 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42)
   have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q16)
   have q45 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q18 13 q16 21 rfl rfl) q44
   have q46 := Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q45
   have q50 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q4 q18 10 _ 21 rfl rfl) (@Tropic.Op.maxX q4 _ q16)
   have q60 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 q15) (@Iff.refl _) (dim_le (Eq.le e))
   have q62 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) 21 rfl rfl
   have q72 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q74 := fun (q1 : ¬HasSt (Obj.Sub.dim U) (wt i (sg U))) => have q28 := (fun (q27 : ¬Tropic.Cmp q4 q5 q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
     (Tropic.Step.cmp_z _ _ _ _ q29) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q11 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q7 21 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29)
     (Tropic.Mag.rootMark q4 q5) :); have q36 := (fun (q26 : Tropic.Cmp q4 q5 q7 q13) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 8 q13 21 rfl rfl) q26 q30
     (Tropic.Mag.rootMark q4 q5) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 8 q13 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q11 21 rfl rfl) q31 (Tropic.Step.cmp_link _ _ _ _ q26 q30) _
     (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q18 8 q13 21 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ q25
     (Tropic.Pack.spot (Nat.pow 21 8)) q37 :); have q64 := (fun (q39 : Tropic.Cmp q4 q5 q7 q14) => have q48 := (Tropic.Op.maxComp q4 q12 q16 (Tropic.Step.cmp_link _ _ _ _ q39 q30) :); have q49 := (Tropic.Lin.ofGood q4 q18 true q14 true q17
     (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q4 q18 12 q17 21 rfl rfl) (Tropic.Step.of_zero _ q17 true q48) :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 10)) q50 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 12))) q49 :); have q55 := (fun (q53 : Tropic.Good q4 true true q14) => have q54 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q4 q12 q16) q53 :); (Tropic.Step.cmp_link _ _ _ _ q39 q30 q54 :) :); have q57 := (fun
     (q40 : ¬Tropic.Promo q4 true q14 q15) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 11 q15 21 rfl rfl) q40 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 11))) q47 _ q51 :); (Tropic.Lin.finish q4 q18 true q14 true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q4 q18 7 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))))
     (Tropic.Lin.plus _ _ _ _ _ q46 _ q52) 0 (@Tropic.checked q4 q18 _ 21 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q59 := (Tropic.Step.cmp_link _ q5 _ _ q58
     (Tropic.Step.cmp_link _ _ _ _ q39 q30) :); have q61 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.plus q4 q18 q5 _ (@Tropic.Mag.weak q4 q18 q5 q5 q7 _ (Tropic.spot_intro q4 q18 2 q7 21 rfl rfl) q14 _
     (Tropic.spot_intro q4 q18 7 q14 21 rfl rfl) q39 q30 (Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q18 q5 q5 q14 _ (Tropic.spot_intro q4 q18 7 q14 21 rfl rfl) q15 _ (Tropic.spot_intro q4 q18 11 q15 21 rfl rfl) q58
     (Tropic.Step.cmp_link _ _ _ _ q39 q30) (Tropic.Mag.rootMark q4 q5))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 11 q15 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q11 21 rfl rfl) q60 q59 _ q61 q62 :);
     (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q18 7 q14 21 rfl rfl) q64 :); have q69 := (fun (q3 : ¬Tropic.Cmp q4 q5 q7 q10) =>
     have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q18 0 q10 21 rfl rfl) q3 :); have q67 := (Tropic.Lin.plus q4 q18 false q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q65 (Tropic.Pack.spot
     (Nat.pow 21 0)) q66 :); (Tropic.Lin.finish q4 q18 false q7 false (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q4 _ 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
     (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.spot
     (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q67) 0 (@Tropic.checked q4 q18 _ 21 rfl rfl) q30 :) :);
     have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q30 :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 0 q10 21 rfl rfl)
     (Classical.byContradiction q69) q30 (Tropic.Mag.rootMark q4 q5) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q10 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q11 21 rfl rfl) q29 q70 _
     (Tropic.Mag.plus _ _ _ _ q32 _ q71) q72 :); (Tropic.Mag.finish _ _ q73 :)
   exact Classical.byContradiction q74)

variable [Nonempty C.Obj]

def present (C : HX G κ) [Nonempty C.Obj] :
    Stage.Presentation (carrier (C := C)) where
  adm _ A := A ∈ Set.range sg
  wt := wt
  wire := wire
  id _ := ⟨Hom.id _, by ext; simp⟩
  comp := by rintro _ _ _ _ _ ⟨g, rfl⟩ ⟨f, rfl⟩; exact ⟨g.comp f, by ext; simp⟩
  adm_bot _ := ⟨⊥, sg_bot⟩
  adm_top _ := ⟨⊤, by ext; simp⟩
  adm_inf := by rintro _ _ _ ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨_, sg_inf U V⟩
  adm_sup := by rintro _ _ _ ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨_, sg_sup U V⟩
  wt_bot i := by
    rw [← sg_bot]
    exact (st i ⊥).unique (by rw [Obj.Sub.dim_bot]; exact HasSt.zero)
  wt_mono := by
    rintro i _ _ ⟨U, rfl⟩ ⟨V, rfl⟩ h
    exact ((st i U).le (st i V)).mpr (dim_le h)
  wt_val := by
    rintro i _ _ ⟨U, rfl⟩ ⟨V, rfl⟩
    rw [← sg_inf, ← sg_sup]
    exact ((st i (U ⊓ V)).add (st i (U ⊔ V))).unique
      (by rw [U.dim_inf_add_sup]; exact (st i U).add (st i V))
  adm_map := by rintro _ _ _ _ ⟨f, rfl⟩ ⟨U, rfl⟩; exact ⟨_, sg_image f U⟩
  adm_comap := by
    rintro _ _ _ _ ⟨f, rfl⟩ ⟨V, rfl⟩
    exact ⟨f.preimage V, by ext; simp⟩
  wt_map := by
    rintro i j _ _ ⟨f, rfl⟩ ⟨U, rfl⟩
    rw [← sg_image, ← sg_ker, ← sg_inf]
    exact ((st j (f.image U)).add (st i (U ⊓ f.ker))).unique
      (by rw [add_comm, f.dim_inf_ker_add_image]; exact st i U)
  has := by
    obtain ⟨X⟩ := ‹Nonempty C.Obj›
    exact ⟨⟨(⊥ : X.Sub).obj, by rw [Obj.Sub.dim_obj, Obj.Sub.dim_bot]; (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        have q3 := @Scale.instIsStrictOrderedRingR G
                                                                        let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                                        have q6 := fun (q1 : @Not (@Grow (Scale.R G) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                                                        exact Classical.byContradiction q6)⟩⟩
  sub := by
    rintro i _ ⟨U, rfl⟩
    refine ⟨⟨U.obj, by rw [U.dim_obj]; exact finite i U⟩,
      arrow U.inc, ⟨_, rfl⟩, (fun _ _ h => U.inc_injective h), ?_⟩
    calc (arrow U.inc).range = sg U.inc.range := by ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom, -Obj.Sub.inc_range]
         _ = sg U := by rw [U.inc_range]
  quo := by
    rintro i _ ⟨U, rfl⟩
    refine ⟨⟨U.quo, by rw [U.dim_quo]; (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q3 := Obj.dim i.X - Obj.Sub.dim U
                                        have q5 := @Scale.instIsStrictOrderedRingR G
                                        let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                                        let q7 := Tropic.Step.one q6
                                        have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                        let q11 := Tropic.Step.two q6
                                        have q12 := Tropic.Op.subRow q6 (Obj.dim i.X) (Obj.Sub.dim U)
                                        let q13 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.Sub.dim U) fun h => Obj.dim i.X) }
                                        have q14 := Tropic.spot_intro q6 q13 2 (Obj.Sub.dim U) 7 rfl rfl
                                        have q15 := Tropic.spot_intro q6 q13 3 (Obj.dim i.X) 7 rfl rfl
                                        have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) _ _ q14 _ _ q15 q12
                                        have q17 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                        have q30 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 7 1)))))) 7 rfl rfl
                                        have q32 := fun (q1 : ¬Grow 2 q3 1) => have q23 := (fun (q18 : Tropic.Cmp q6 q11 q3 (Obj.dim i.X)) => have q19 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :);
                                          have q20 := (Tropic.Mag.weak _ _ _ q11 _ _ q15 _ _ (Tropic.spot_intro q6 q13 0 q7 7 rfl rfl) (@Tag.bound G κ C i) q19 (Tropic.Mag.rootMark q6 q11) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) _ _ q15 q18 (Tropic.Step.cmp_z q6 q11 q3 q7 q1) (Tropic.Mag.rootMark q6 q11) :); have q22 := (Tropic.Mag.forceOut _ _ _ q11 _ _
                                          (Tropic.spot_intro q6 q13 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q20 _ q21) (@Tropic.checked q6 q13 _ 7 rfl rfl) :);
                                          (Tropic.Mag.finish _ _ q22 :) :); have q26 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 (Obj.Sub.dim U)) => have q24 := (Tropic.Lin.plus q6 q13 false q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                          (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q23) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q10) :); (Tropic.Lin.finish _ _ _ _ true _
                                          (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q24) 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :) :);
                                          have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :); have q28 := (Tropic.Mag.weak _ _ _ q11 _ _ q14 _ _
                                          (Tropic.spot_intro q6 q13 0 q7 7 rfl rfl) (@finite G κ C i U) q27 (Tropic.Mag.rootMark q6 q11) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) _ _ q14
                                          (Classical.byContradiction q26) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) (Tropic.Mag.rootMark q6 q11) :); have q31 := (Tropic.Mag.forceOut _ _ _ q11 _ _ (Tropic.spot_intro q6 q13 0 q7 7 rfl rfl) _ _
                                          (Tropic.spot_intro q6 q13 1 q3 7 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :)
                                        exact Classical.byContradiction q32)⟩,
      arrow U.proj, ⟨_, rfl⟩, (fun _ => U.proj_surjective _), ?_⟩
    rw [← sg_ker, U.proj_ker]
  prod i j := by
    refine ⟨⟨i.X ×ₕ j.X, by rw [HX.Obj.dim_prod]; (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 := Obj.dim i.X + Obj.dim j.X
                                                   have q5 := @Scale.instIsStrictOrderedRingR G
                                                   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                                                   let q7 := Tropic.Step.one q6
                                                   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                   let q11 := Tropic.Step.two q6
                                                   have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim j.X) fun h => Obj.dim i.X) }) 3
                                                     (Obj.dim i.X) 7 rfl rfl
                                                   have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim j.X) fun h => Obj.dim i.X) }) 2
                                                     (Obj.dim j.X) 7 rfl rfl
                                                   have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim j.X) fun h =>
                                                     Obj.dim i.X) }) 1 q3 7 rfl rfl
                                                   have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Scale.R G) q3)
                                                   have q16 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                   have q25 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim j.X) fun h =>
                                                     Obj.dim i.X) }) 0 q7 7 rfl rfl
                                                   have q28 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim j.X) fun h => Obj.dim i.X) })
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                   have q30 := fun (q1 : ¬Grow 2 q3 1) => have q20 := (fun (q17 : Tropic.Cmp q6 q11 q3 (Obj.dim i.X)) => have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q11 q11 _ _ q12 q7 _
                                                     (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) (@Tag.bound G κ C i) (@Tropic.Step.cmp_link q6 q11 q3 _ q17 (@Tropic.Step.cmp_z q6 q11 q3 q7 q1)) (@Tropic.Mag.rootMark q6 q11)) _
                                                     (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 _ _ q12 q17 (@Tropic.Step.cmp_z q6 q11 q3 q7 q1) (@Tropic.Mag.rootMark q6 q11)) :); have q19 := (Tropic.Mag.forceOut _ _ _ q11 _ _
                                                     (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ q14 q1 q9 _ q18 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3
                                                     (Obj.dim j.X)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q20) (Tropic.Pack.spot (Nat.pow 7 2))
                                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q10) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0
                                                     (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23)
                                                     (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :); have q26 := (Tropic.Mag.weak _ _ _ q11 _ _ q13 _ _ q25 (@Tag.bound G κ C j) q24 (Tropic.Mag.rootMark q6 q11) :);
                                                     have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 _ _ q13 (Classical.byContradiction q23) (Tropic.Step.cmp_z q6 q11 q3 q7 q1)
                                                     (Tropic.Mag.rootMark q6 q11)) :); have q29 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q25 _ _ q14 q1 q9 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                                                   exact Classical.byContradiction q30)⟩,
      arrow (Hom.fst _ _), ⟨_, rfl⟩,
      arrow (Hom.snd _ _), ⟨_, rfl⟩,
      arrow (Hom.inl _ _), ⟨_, rfl⟩,
      arrow (Hom.inr _ _), ⟨_, rfl⟩,
      ?_, ?_⟩
    · intros; simp
    · intro; dsimp [carrier]; ext <;> simp

def raw : Cold C (present C).stage where
  mark X h := ((present C).obj ⟨X, h⟩).mark
  hom {X Y} h k f := (present C).hom (i := ⟨X, h⟩) (j := ⟨Y, k⟩)
    (f := arrow f) ⟨_, rfl⟩
  lifts {X} _ w := by
    obtain ⟨U, h⟩ : w.sg ∈ Set.range sg := w.adm
    exact ⟨U, fun z => show z ∈ w.sg ↔ _ from by rw [← h]; rfl⟩
  cuts {X} h U := ⟨⟨sg U, ⟨_, rfl⟩⟩, st ⟨X, h⟩ U, fun _ => Iff.rfl⟩

end Realize

namespace Cold

@[expose] public def Covers {D : Stage} (P : Cold C D) : Prop :=
  ∀ x, ∃ X, Nonempty (P.Link X x)

public theorem Covers.bounded {D : Stage} {P : Cold C D} (h : P.Covers) : D.Bounded := by
  refine ⟨{ X : C.Obj // X.dim ≼ 1 }, fun X => P.obj X X.property, fun x => ?_⟩
  obtain ⟨X, ⟨l⟩⟩ := h x
  exact ⟨⟨X, l.finite⟩, ⟨l.iso.symm⟩⟩

public theorem exists_cover (C : HX G κ) [Nonempty C.Obj] :
    ∃ (D : Stage) (P : Cold C D), P.Covers := by
  refine ⟨_, Realize.raw, fun x => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := (Realize.present C).cover x
  exact ⟨i.X, ⟨⟨i.bound, e⟩⟩⟩

end OAI.NumberTheory.ShaFiniteness.RC.Cold
