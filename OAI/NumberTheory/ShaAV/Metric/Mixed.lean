-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.EC.World
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Mixed differences in an ultrametric field

Consider bounded functions on a square of four points, with differences
≤ r and mixed difference ≤ r². This property is stable under integral
polynomial operations.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.Mixed

abbrev Quad := Bool × Bool → ℂ

def diff (f : Quad) : ℂ :=
  f (true,true) - f (true,false) - f (false,true) + f (false,false)

structure Small (w : World) (r : ℝ) (f : Quad) : Prop where
  base (p) : w.v (f p) ≤ 1
  close (p) : w.v (f p - f (false,false)) ≤ r

structure Flat (w : World) (r : ℝ) (f : Quad) : Prop extends Small w r f where
  mixed : w.v (diff f) ≤ r ^ 2

variable {w : World} {r : ℝ} {f g : Quad}

lemma flat_const (hr : 0 ≤ r) {a : ℂ} (ha : w.v a ≤ 1) :
    Flat w r (fun _ => a) where
  base _ := ha
  close _ := by simpa
  mixed := by simpa [diff] using sq_nonneg r

variable [Mist.Ultra w.v]

lemma Flat.add (hf : Flat w r f) (hg : Flat w r g) : Flat w r (f+g) where
  base p := by
    rw [Pi.add_apply]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (World.v w) (f p + g p)
     let q3 : ℝ := Tropic.Step.one Mist.kit
     have q4 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
     let q6 := DFunLike.coe (World.v w) (f p)
     let q7 := DFunLike.coe (World.v w) (g p)
     let q8 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h =>
                                             Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)))) }
     have q9 := Tropic.spot_intro Mist.kit q8 1 (Real.log q3) 13 rfl rfl
     have q10 := Tropic.spot_intro Mist.kit q8 2 (Real.log q2) 13 rfl rfl
     have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 0 q5 13 rfl rfl) _ _ q9 _ _ q10 q4
     have q12 := Tropic.spot_intro Mist.kit q8 4 (Real.log q6) 13 rfl rfl
     have q13 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
     have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 3 _ 13 rfl rfl) _ _ q9 _ _ q12 q13
     have q15 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
     have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 5 _ 13 rfl rfl) _ _ q12 _ _ q10 q15
     have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
     have q23 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q3)) (Tropic.Op.leSub Mist.kit q7 q3) (Small.base (toSmall hg) p)
     have q24 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (g p)
     have q26 := fun (q22 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q7 q3 true q23 q22 (And.left q24)
     have q28 := Tropic.spot_intro Mist.kit q8 7 (Real.log q7) 13 rfl rfl
     have q29 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q3)
     have q30 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 6 _ 13 rfl rfl) _ _ q9 _ _ q28 q29
     have q31 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q2)
     have q32 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 8 _ 13 rfl rfl) _ _ q10 _ _ q28 q31
     have q33 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzNeg _ _ _ q32)
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q33
     have q39 := Tropic.spot_intro Mist.kit q8 8 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) 13 rfl rfl
     have q49 := @Iff.mp (q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (Small.base (toSmall hf) p)
     have q55 := fun (q1 : ¬q2 ≤ 1) => have q21 := (fun (q19 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q20 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
       (Tropic.Op.leSub Mist.kit q2 q3) q19 :); (q1 q20 :) :); have q36 := (Mist.Rule.bridge_pn q2 q3 false q21 (Classical.byContradiction q26) :); have q43 := (Mist.Rule.bridge_s q2 q3 false q21 (Tropic.Step.pos_one Mist.kit) :);
       have q45 := (fun (q27 : ¬DFunLike.coe (World.v w) (f p + g p) ≤ DFunLike.coe (World.v w) (f p)) => have q35 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q2)) (Tropic.Op.eqSub Mist.kit q7 q2)
       (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ _ _ qi1)) q27) :); have q37 := (Mist.Rule.bridge_np q7 q2 false (Tropic.Step.of_zero _ _ false q35) q36 :); have q38 := (Tropic.Lin.ofGood _ _ true q5 true _ _
       (@Tropic.spot_intro _ q8 6 _ 13 rfl rfl) (Mist.Rule.bridge_lr q7 q3 false q23 q37) :); have q40 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q35) :);
       have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q38 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q39 q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q5 _ q34) _ q41 :); (Tropic.Lin.finish Mist.kit q8 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro Mist.kit q8 0 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 8)))) q42 0 (@Tropic.checked _ q8 _ 13 rfl rfl) q43 :) :);
       have q46 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) (Classical.byContradiction q45) :); have q48 := (fun (q18 : Tropic.Good Mist.kit true true q6) =>
       Mist.Rule.bridge_pn q2 q3 false q21 (Classical.byContradiction q26) (Mist.Rule.bridge_nn q2 q6 true q46 q18) :); have q50 := (Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q8 3 _ 13 rfl rfl)
       (Mist.Rule.bridge_lr q6 q3 false q49 q48) :); have q51 := (Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q8 5 _ 13 rfl rfl) (Mist.Rule.bridge_lr q2 q6 false q46 q36) :); have q52 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q17) _ q52 :);
       (Tropic.Lin.finish Mist.kit q8 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q53 0 (@Tropic.checked _ q8 _ 13 rfl rfl) q43 :)
     exact Classical.byContradiction q55)
  close p := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := (false, false)
     let q3 := f p - f q2
     let q4 := DFunLike.coe (World.v w) (q3 + (g p - g q2))
     let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log r)
     let q6 := DFunLike.coe (World.v w) (f p - f q2)
     let q7 := DFunLike.coe (World.v w) (g p - g q2)
     let q8 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => Real.log q4) fun h =>
                                             Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q6))
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)))) }
     have q9 := Tropic.spot_intro Mist.kit q8 1 (Real.log r) 13 rfl rfl
     have q10 := Tropic.spot_intro Mist.kit q8 2 (Real.log q4) 13 rfl rfl
     have q11 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log r)
     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 0 q5 13 rfl rfl) _ _ q9 _ _ q10 q11
     have q13 := Tropic.spot_intro Mist.kit q8 3 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)) 13 rfl rfl
     have q14 := Tropic.spot_intro Mist.kit q8 4 (Real.log q6) 13 rfl rfl
     have q15 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log r)
     have q16 := Tropic.spot_intro Mist.kit q8 5 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q6)) 13 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q6)
     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q9 _ _ q14 q15) _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q14 _ _ q10 q17)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q18
     have q25 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 r)) (Tropic.Op.leSub Mist.kit q7 r) (Small.close (toSmall hg) p)
     have q26 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (g p - g q2)
     have q28 := fun (q24 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_np q7 r true q25 q24 (And.left q26)
     have q30 := Tropic.spot_intro Mist.kit q8 6 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) 13 rfl rfl
     have q31 := Tropic.spot_intro Mist.kit q8 7 (Real.log q7) 13 rfl rfl
     have q32 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log r)
     have q33 := Tropic.spot_intro Mist.kit q8 8 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) 13 rfl rfl
     have q34 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q4)
     have q35 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q10 _ _ q31 q34)
     have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q9 _ _ q31 q32) _ q35
     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q36
     have q53 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 r)) (Tropic.Op.leSub Mist.kit q6 r) (Small.close (toSmall hf) p)
     have q63 := fun (q1 : ¬q4 ≤ r) => have q23 := (fun (q21 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 r)) => have q22 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 r))
       (Tropic.Op.leSub Mist.kit q4 r) q21 :); (q1 q22 :) :); have q39 := (Mist.Rule.bridge_pn q4 r false q23 (Classical.byContradiction q28) :); have q49 := (fun (q29 : ¬DFunLike.coe (World.v w) (q3 + (g p - g q2)) ≤ DFunLike.coe
       (World.v w) q3) => have q38 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q4)) (Tropic.Op.eqSub Mist.kit q7 q4) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ q3 _ qi1)) q29) :);
       have q40 := (Mist.Rule.bridge_np q7 q4 false (Tropic.Step.of_zero _ _ false q38) q39 :); have q41 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q30 (Mist.Rule.bridge_lr q7 r false q25 q40) :); have q42 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) false (Mist.Rule.bridge_eq _ _ q38) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q41 (Tropic.Pack.spot (Nat.pow 13 8))
       (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q33 q42) :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q37) _ q43 :); have q47 := (fun (q45 : Tropic.Good Mist.kit true true r) => Mist.Rule.bridge_np q7 q4 false
       (Tropic.Step.of_zero _ _ false q38) q39 (Mist.Rule.bridge_nn q7 r true q25 q45) :); (Tropic.Lin.finish Mist.kit q8 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro Mist.kit q8 0 q5 13 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
       (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 8)))) q44 0
       (@Tropic.checked _ q8 _ 13 rfl rfl) (Mist.Rule.bridge_s q4 r false q23 q47) :) :); have q50 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6)) (Tropic.Op.leSub Mist.kit q4 q6)
       (Classical.byContradiction q49) :); have q52 := (fun (q20 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q4 r false q23 (Classical.byContradiction q28) (Mist.Rule.bridge_nn q4 q6 true q50 q20) :);
       have q54 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q13 (Mist.Rule.bridge_lr q6 r false q53 q52) :); have q55 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q16 (Mist.Rule.bridge_lr q4 q6 false q50 q39) :);
       have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q5 _ q19) _ q56 :); have q61 := (fun (q58 : Tropic.Good Mist.kit true true r) => have q59 := (Mist.Rule.bridge_nn q4 q6 true q50 (Mist.Rule.bridge_nn q6 r true q53 q58) :);
       (Mist.Rule.bridge_pn q4 r false q23 (Classical.byContradiction q28) q59 :) :); (Tropic.Lin.finish Mist.kit q8 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                         (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
                                                                                         (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                                                         (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q57 0 (@Tropic.checked _ q8 _ 13 rfl rfl)
                                                                                         (Mist.Rule.bridge_s q4 r false q23 q61) :)
     exact Classical.byContradiction q63)
  mixed := by
    rw [show diff (f+g) = diff f + diff g by unfold diff; simp only [Pi.add_apply]; ring]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (World.v w) (diff f + diff g)
     let q3 : ℝ := Tropic.Op.pow Mist.kit r 2
     let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
     let q5 := DFunLike.coe (World.v w) (diff f)
     let q6 := DFunLike.coe (World.v w) (diff g)
     let q7 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h =>
                                             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5))
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)))) }
     have q8 := Tropic.spot_intro Mist.kit q7 1 (Real.log q3) 13 rfl rfl
     have q9 := Tropic.spot_intro Mist.kit q7 2 (Real.log q2) 13 rfl rfl
     have q10 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 0 q4 13 rfl rfl) _ _ q8 _ _ q9 q10
     have q12 := Tropic.spot_intro Mist.kit q7 4 (Real.log q5) 13 rfl rfl
     have q13 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q3)
     have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q7 3 _ 13 rfl rfl) _ _ q8 _ _ q12 q13
     have q15 := Tropic.spot_intro Mist.kit q7 5 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) 13 rfl rfl
     have q16 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q5)
     have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q12 _ _ q9 q16)
     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q17
     have q24 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (mixed hg)
     have q25 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (diff g)
     have q27 := fun (q23 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q6 q3 true q24 q23 (And.left q25)
     have q29 := Tropic.spot_intro Mist.kit q7 7 (Real.log q6) 13 rfl rfl
     have q30 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
     have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q7 6 _ 13 rfl rfl) _ _ q8 _ _ q29 q30
     have q32 := Tropic.spot_intro Mist.kit q7 8 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)) 13 rfl rfl
     have q33 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q2)
     have q34 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q9 _ _ q29 q33)
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzPlus _ _ _ q31 _ q34)
     have q51 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q3)) (Tropic.Op.leSub Mist.kit q5 q3) (mixed hf)
     have q61 := fun (q1 : (¬q2 ≤ r ^ 2 :)) => have q22 := (fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q21 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
       (Tropic.Op.leSub Mist.kit q2 q3) q20 :); (q1 q21 :) :); have q37 := (Mist.Rule.bridge_pn q2 q3 false q22 (Classical.byContradiction q27) :); have q47 := (fun (q28 : ¬DFunLike.coe (World.v w) (diff f + diff g) ≤ DFunLike.coe
       (World.v w) (diff f)) => have q36 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q2)) (Tropic.Op.eqSub Mist.kit q6 q2) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ _ _ qi1)) q28) :);
       have q38 := (Mist.Rule.bridge_np q6 q2 false (Tropic.Step.of_zero _ _ false q36) q37 :); have q39 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q7 6 _ 13 rfl rfl) (Mist.Rule.bridge_lr q6 q3 false q24 q38) :);
       have q40 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q36) :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q39
       (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q32 q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q35) _ q41 :); have q45 := (fun (q43 : Tropic.Good Mist.kit true true q3) =>
       Mist.Rule.bridge_np q6 q2 false (Tropic.Step.of_zero _ _ false q36) q37 (Mist.Rule.bridge_nn q6 q3 true q24 q43) :); (Tropic.Lin.finish Mist.kit q7 true q4 true (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.spot_intro Mist.kit q7 0 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))
       (Tropic.Pack.spot (Nat.pow 13 8)))) q42 0 (@Tropic.checked _ q7 _ 13 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q22 q45) :) :); have q48 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5))
       (Tropic.Op.leSub Mist.kit q2 q5) (Classical.byContradiction q47) :); have q50 := (fun (q19 : Tropic.Good Mist.kit true true q5) => Mist.Rule.bridge_pn q2 q3 false q22 (Classical.byContradiction q27)
       (Mist.Rule.bridge_nn q2 q5 true q48 q19) :); have q52 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q7 3 _ 13 rfl rfl) (Mist.Rule.bridge_lr q5 q3 false q51 q50) :);
       have q53 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q15 (Mist.Rule.bridge_lr q2 q5 false q48 q37) :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q52 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q18) _ q54 :); have q59 := (fun (q56 : Tropic.Good Mist.kit true true q3) => have q57 := (Mist.Rule.bridge_nn q2 q5 true q48
       (Mist.Rule.bridge_nn q5 q3 true q51 q56) :); (Mist.Rule.bridge_pn q2 q3 false q22 (Classical.byContradiction q27) q57 :) :);
       (Tropic.Lin.finish Mist.kit q7 true q4 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q55 0 (@Tropic.checked _ q7 _ 13 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q22 q59) :)
     exact Classical.byContradiction q61)

lemma Small.leibniz (hf : Small w r f) (hg : Small w r g) :
    w.v (diff (f*g) - f (false,false) * diff g - g (false,false) * diff f) ≤ r ^ 2 := by
  let h p := (f p - f (false,false)) * (g p - g (false,false))
  have hh (p) : w.v (h p) ≤ r ^ 2 := by
    unfold h
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (false, false)
     let q3 := DFunLike.coe (World.v w) ((f p - f q2) * (g p - g q2))
     let q4 : ℝ := Tropic.Op.pow Mist.kit r 2
     let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)
     let q6 := DFunLike.coe (World.v w) (f p - f q2)
     let q7 := DFunLike.coe (World.v w) (g p - g q2)
     let q8 : ℝ := Tropic.Op.mul Mist.kit q6 q7
     have q9 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 2 q5 25 rfl rfl
     have q10 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                 (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 0 (Real.log q4) 25 rfl rfl
     have q11 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                 (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 3 (Real.log q3) 25 rfl rfl
     have q12 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
     have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12)
     have q14 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                 (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 4 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)) 25 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                 (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 1 (Real.log r) 25 rfl rfl
     have q16 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                 (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 5 (Real.log q6) 25 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log r)
     have q18 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) 1 2 (@Mist.Rule.log_pow r 2)) _ q18
     have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q11 _ _ (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) (@Mist.Rule.eq_log q3 q8 (@Mist.Abs.mul _ _ _ _ _)))
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 25 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q20
     have q22 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                 (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 6 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) 25 rfl rfl
     have q23 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                 (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 7 (Real.log q7) 25 rfl rfl
     have q24 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log r)
     have q25 := Tropic.Lin.radd _ _ _ _ q16 _ _ q23 _ _ (@Tropic.spot_intro _ _ 8 _ 25 rfl rfl) rfl
     have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q15 _ _ q23 q24) _ q25
     have q27 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q21)
     have q32 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f p - f q2) (g p - g q2)
     have q37 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 r)) (Tropic.Op.leSub Mist.kit q6 r) (close hf p)
     have q45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 r)) (Tropic.Op.leSub Mist.kit q7 r) (close hg p)
     have q59 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5)
                                                 (Tropic.fork Mist.kit 3 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6)
       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) 25 rfl rfl
     have q70 := fun (q1 : (¬q3 ≤ r ^ 2 :)) => have q31 := (fun (q29 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => have q30 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4))
       (Tropic.Op.leSub Mist.kit q3 q4) q29 :); (q1 q30 :) :); have q36 := (fun (q28 : Tropic.Good Mist.kit true true q6) => have q33 := (Tropic.Step.prod_sign _ _ q7 q8 rfl _ false q28 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
       have q34 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q32) q33 :); (Mist.Rule.bridge_pn q3 q4 false q31 (Tropic.Step.pow_even Mist.kit r q4 1 rfl) q34 :) :);
       have q38 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q14 (Mist.Rule.bridge_lr q6 r false q37 q36) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 4))) q38 :); have q44 := (fun (q40 : Tropic.Good Mist.kit true true q7) => have q41 := (Tropic.Step.prod_sign _ q6 _ q8 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q40 :); have q42 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q32) q41 :); (Mist.Rule.bridge_pn q3 q4 false q31 (Tropic.Step.pow_even Mist.kit r q4 1 rfl) q42 :) :);
       have q46 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q22 (Mist.Rule.bridge_lr q7 r false q45 q44) :); have q51 := (fun (q47 : Tropic.Good Mist.kit false false q6) => have q48 := (Tropic.Step.prod_sign _ _ q7 q8 rfl _ false
       (Tropic.Step.of_zero Mist.kit q6 true q47) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q49 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q32) q48 :);
       (Mist.Rule.bridge_pn q3 q4 false q31 (Tropic.Step.pow_even Mist.kit r q4 1 rfl) q49 :) :); have q56 := (fun (q52 : Tropic.Good Mist.kit false false q7) => have q53 := (Tropic.Step.prod_sign _ q6 _ q8 rfl false _ (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q7 true q52) :); have q54 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q32) q53 :);
       (Mist.Rule.bridge_pn q3 q4 false q31 (Tropic.Step.pow_even Mist.kit r q4 1 rfl) q54 :) :); have q57 := (Tropic.Step.prod_nz Mist.kit q6 q7 q8 rfl q51 q56 :); have q58 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) false (Mist.Rule.log_mul _ _ _ rfl q57) :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q46 (Tropic.Pack.spot
       (Nat.pow 25 9)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q59 q58) :); have q68 := (fun (q61 : Tropic.Good Mist.kit true true q4) => have q62 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit r q4 1 rfl) q61 :);
       have q63 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q4 1 rfl) q62 :); have q64 := (Mist.Rule.bridge_nn q7 r true q45
       (Tropic.Step.of_zero Mist.kit r true q63) :); have q65 := (Tropic.Step.prod_sign Mist.kit q6 q7 q8 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q64 :); have q66 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
       (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q32) q65 :); (Mist.Rule.bridge_pn q3 q4 false q31 (Tropic.Step.pow_even Mist.kit r q4 1 rfl) q66 :) :);
       (Tropic.Lin.finish Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3
                                        (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q6) (Tropic.fork Mist.kit 6 (fun h =>
          Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
          (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) true q5 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
          (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
          (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 6))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q60) 0 (@Tropic.checked _ _ _ 25 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q31 q68) :)
     exact Classical.byContradiction q70)
  rw [show diff (f*g) - f (false,false) * diff g - g (false,false) * diff f =
    h (true,true) - h (true,false) - h (false,true) by
      simp only [diff, Pi.mul_apply, h]; ring]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := h (true, true)
   let q3 := (true, false)
   let q4 := q2 - h q3
   let q5 := (false, true)
   let q6 := DFunLike.coe (World.v w) (q4 - h q5)
   let q7 : ℝ := Tropic.Op.pow Mist.kit r 2
   let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)
   let q9 := DFunLike.coe (World.v w) q2
   let q10 := DFunLike.coe (World.v w) q4
   let q11 := DFunLike.coe (World.v w) (h q5)
   let q12 := DFunLike.coe (World.v w) (h q3)
   let q13 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q8) (Tropic.fork Mist.kit 1 (fun h => Real.log q7) fun h => Real.log q6)) (Tropic.fork Mist.kit 4
                                            (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q7)) fun h => Real.log q9) (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q10))
                                            fun h => Real.log q10))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q9)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q11) (Real.log q7)) fun h => Real.log q11)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q6)) fun h => Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q7))
     (Tropic.fork Mist.kit 12 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q10)))) }
   have q14 := Tropic.spot_intro Mist.kit q13 1 (Real.log q7) 17 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit q13 2 (Real.log q6) 17 rfl rfl
   have q16 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q7)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q8 17 rfl rfl) _ _ q14 _ _ q15 q16
   have q18 := Tropic.spot_intro Mist.kit q13 3 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q7)) 17 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit q13 4 (Real.log q9) 17 rfl rfl
   have q20 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q7)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q14 _ _ q19 q20)
   have q22 := Tropic.spot_intro Mist.kit q13 5 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q10)) 17 rfl rfl
   have q23 := Tropic.spot_intro Mist.kit q13 6 (Real.log q10) 17 rfl rfl
   have q24 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q10)
   have q25 := Tropic.spot_intro Mist.kit q13 7 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q9)) 17 rfl rfl
   have q26 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q9)
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q15 q24) _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q19 _ _ q23 q26)
   have q28 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q27)
   have q29 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q7)) (Tropic.Op.leSub Mist.kit q9 q7) (hh (true, true))
   have q35 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q7)) (Tropic.Op.leSub Mist.kit q11 q7) (hh q5)
   have q36 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f q5 - f (false, false)) (g q5 - g (false, false))
   have q37 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe (World.v w) (f q5 - f (false, false))) (DFunLike.coe (World.v w) (g q5 - g (false, false))) (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (f q5 - f (false, false)))
     (DFunLike.coe (World.v w) (g q5 - g (false, false)))) rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q38 := @Iff.mpr (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (f q5 - f (false, false))) (DFunLike.coe (World.v w) (g q5 - g (false, false)))))
     (Mist.Rule.eq_sign _ _ false q36) q37
   have q39 := fun (q34 : ¬Tropic.Good Mist.kit true false q7) => Mist.Rule.bridge_np q11 q7 true q35 q34 q38
   have q41 := Tropic.spot_intro Mist.kit q13 8 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) 17 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit q13 9 (Real.log q11) 17 rfl rfl
   have q43 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q7)
   have q44 := Tropic.spot_intro Mist.kit q13 10 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q6)) 17 rfl rfl
   have q45 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q6)
   have q46 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q44 _ _ q15 _ _ q42 q45)
   have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q14 _ _ q42 q43) _ q46
   have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q47
   have q63 := Tropic.spot_intro Mist.kit q13 13 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q10)) 17 rfl rfl
   have q64 := Tropic.spot_intro Mist.kit q13 12 (Real.log q12) 17 rfl rfl
   have q65 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q10)
   have q66 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q63 _ _ q23 _ _ q64 q65)
   have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q15 q24) _ q66
   have q68 := Tropic.spot_intro Mist.kit q13 11 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q7)) 17 rfl rfl
   have q69 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q7)
   have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.radd _ _ _ _ q68 _ _ q14 _ _ q64 q69)
   have q71 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q67)
   have q72 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q7)) (Tropic.Op.leSub Mist.kit q12 q7) (hh q3)
   have q101 := fun (q1 : (¬q6 ≤ r ^ 2 :)) => have q33 := (fun (q31 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) => have q32 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7))
     (Tropic.Op.leSub Mist.kit q6 q7) q31 :); (q1 q32 :) :); have q50 := (Mist.Rule.bridge_pn q6 q7 false q33 (Classical.byContradiction q39) :); have q60 := (fun (q40 : ¬DFunLike.coe (World.v w) (q4 - h q5) ≤ q10) => have q49 := (@Iff.mp _
     (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q11 q6)) (Tropic.Op.eqSub Mist.kit q11 q6) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ q4 _ qi1)) q40) :); have q51 := (Mist.Rule.bridge_np q11 q6 false
     (Tropic.Step.of_zero _ _ false q49) q50 :); have q52 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q41 (Mist.Rule.bridge_lr q11 q7 false q35 q51) :); have q53 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q11)
     (Real.log q6)) false (Mist.Rule.bridge_eq _ _ q49) :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q52 (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q44 q53) :);
     have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q48) _ q54 :); have q58 := (fun (q56 : Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q11 q6 false (Tropic.Step.of_zero _ _ false q49) q50
     (Mist.Rule.bridge_nn q11 q7 true q35 q56) :); (Tropic.Lin.finish Mist.kit q13 true q8 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro Mist.kit q13 0 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 10)))) q55 0 (@Tropic.checked _ q13 _ 17 rfl rfl)
     (Mist.Rule.bridge_s q6 q7 false q33 q58) :) :); have q61 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q10)) (Tropic.Op.leSub Mist.kit q6 q10) (Classical.byContradiction q60) :); have q76 := (fun
     (q74 : Tropic.Good Mist.kit true true q10) => Mist.Rule.bridge_pn q6 q7 false q33 (Classical.byContradiction q39) (Mist.Rule.bridge_nn q6 q10 true q61 q74) :); have q80 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q22
     (Mist.Rule.bridge_lr q6 q10 false q61 q50) :); have q87 := (fun (q62 : ¬DFunLike.coe (World.v w) (q2 - h q3) ≤ DFunLike.coe (World.v w) q2) => have q73 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q12 q10))
     (Tropic.Op.eqSub Mist.kit q12 q10) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ q2 _ qi1)) q62) :); have q77 := (Mist.Rule.bridge_np q12 q10 false (Tropic.Step.of_zero _ _ false q73) q76 :);
     have q78 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q68 (Mist.Rule.bridge_lr q12 q7 false q72 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _ _ q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) q78 :);
     have q81 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q10)) false (Mist.Rule.bridge_eq _ _ q73) :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q80
     (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q63 q81) :); have q85 := (fun (q83 : Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q12 q10 false (Tropic.Step.of_zero _ _ false q73) q76
     (Mist.Rule.bridge_nn q12 q7 true q72 q83) :); (Tropic.Lin.finish Mist.kit q13 true q8 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro Mist.kit q13 0 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 12))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q82) 0
     (@Tropic.checked _ q13 _ 17 rfl rfl) (Mist.Rule.bridge_s q6 q7 false q33 q85) :) :); have q88 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q9)) (Tropic.Op.leSub Mist.kit q10 q9)
     (Classical.byContradiction q87) :); have q91 := (fun (q30 : Tropic.Good Mist.kit true true q9) => have q89 := (Mist.Rule.bridge_nn q6 q10 true q61 (Mist.Rule.bridge_nn q10 q9 true q88 q30) :); (Mist.Rule.bridge_pn q6 q7 false q33
     (Classical.byContradiction q39) q89 :) :); have q92 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q18 (Mist.Rule.bridge_lr q9 q7 false q29 q91) :); have q93 := (Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3))) q92 :); have q94 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q25 (Mist.Rule.bridge_lr q10 q9 false q88 q76) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q80
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q94 :); have q99 := (fun (q96 : Tropic.Good Mist.kit true true q7) => have q97 := (Mist.Rule.bridge_nn q10 q9 true q88 (Mist.Rule.bridge_nn q9 q7 true q29 q96) :);
     (Mist.Rule.bridge_pn q6 q7 false q33 (Classical.byContradiction q39) (Mist.Rule.bridge_nn q6 q10 true q61 q97) :) :);
     (Tropic.Lin.finish Mist.kit q13 true q8 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
        (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q95) 0 (@Tropic.checked _ q13 _ 17 rfl rfl)
        (Mist.Rule.bridge_s q6 q7 false q33 q99) :)
   exact Classical.byContradiction q101)

lemma Flat.mul (hf : Flat w r f) (hg : Flat w r g) : Flat w r (f*g) where
  base p := by
    rw [Pi.mul_apply]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (f p * g p)
     let q3 : ℝ := Tropic.Step.one Mist.kit
     have q4 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
     let q6 := DFunLike.coe (World.v w) (f p)
     let q7 := DFunLike.coe (World.v w) (g p)
     let q8 : ℝ := Tropic.Op.mul Mist.kit q6 q7
     have q9 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q7) (Real.log q3)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6)
       (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 0 q5 23 rfl rfl
     have q10 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q7) (Real.log q3)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6)
       (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 1 (Real.log q3) 23 rfl rfl
     have q11 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q7) (Real.log q3)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6)
       (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 2 (Real.log q2) 23 rfl rfl
     have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q4)
     have q13 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
     have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 23 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro _ _ 4 _ 23 rfl rfl) q13
     have q15 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q3)
     have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 23 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) q15
     have q17 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
     have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q11 _ _ (@Tropic.spot_intro _ _ 9 _ 23 rfl rfl) (@Mist.Rule.eq_log q2 q8 (@Mist.Abs.mul _ _ _ _ _)))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) rfl) _ q19
     have q21 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
     have q22 := Tropic.Step.of_zero Mist.kit (Real.log q3) true Real.log_one
     have q23 := Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q10 q22)
     have q29 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q3)) (Tropic.Op.leSub Mist.kit q7 q3) (Small.base (toSmall hg) p)
     have q30 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (g p)
     have q32 := fun (q28 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q7 q3 true q29 q28 (And.left q30)
     have q33 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f p) (g p)
     have q38 := @Iff.mp (q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (Small.base (toSmall hf) p)
     have q39 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q7) (Real.log q3)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6)
       (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 3 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) 23 rfl rfl
     have q46 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q7) (Real.log q3)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6)
       (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 5 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) 23 rfl rfl
     have q60 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q7) (Real.log q3)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6)
       (Real.log q7)) (Real.log q8)) fun h => Real.log q8))) }) 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) 23 rfl rfl
     have q69 := fun (q1 : ¬q2 ≤ 1) => have q27 := (fun (q25 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q26 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
       (Tropic.Op.leSub Mist.kit q2 q3) q25 :); (q1 q26 :) :); have q37 := (fun (q24 : Tropic.Good Mist.kit true true q6) => have q34 := (Tropic.Step.prod_sign Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) true false q24 (And.left q30) :);
       have q35 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q33) q34 :); (Mist.Rule.bridge_pn q2 q3 false q27 (Classical.byContradiction q32) q35 :) :);
       have q40 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q39 (Mist.Rule.bridge_lr q6 q3 false q38 q37) :); have q45 := (fun (q41 : Tropic.Good Mist.kit true true q7) => have q42 := (Tropic.Step.prod_sign _ q6 _ q8 rfl false _
       (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q41 :); have q43 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q33) q42 :); (Mist.Rule.bridge_pn q2 q3 false q27
       (Classical.byContradiction q32) q43 :) :); have q47 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q46 (Mist.Rule.bridge_lr q7 q3 false q29 q45) :); have q52 := (fun (q48 : Tropic.Good Mist.kit false false q6) =>
       have q49 := (Tropic.Step.prod_sign Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) true false (Tropic.Step.of_zero Mist.kit q6 true q48) (And.left q30) :); have q50 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q33) q49 :); (Mist.Rule.bridge_pn q2 q3 false q27 (Classical.byContradiction q32) q50 :) :); have q57 := (fun (q53 : Tropic.Good Mist.kit false false q7) =>
       have q54 := (Tropic.Step.prod_sign _ q6 _ q8 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q7 true q53) :); have q55 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q33) q54 :); (Mist.Rule.bridge_pn q2 q3 false q27 (Classical.byContradiction q32) q55 :) :); have q58 := (Tropic.Step.prod_nz Mist.kit q6 q7 q8 rfl q52 q57 :);
       have q59 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) false (Mist.Rule.log_mul _ _ _ rfl q58) :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 5))) q47 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q60 q59) :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q40 _ q61 :);
       have q67 := (fun (q63 : Tropic.Good Mist.kit true true q3) => have q64 := (Tropic.Step.prod_sign Mist.kit q6 q7 q8 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q7 q3 true q29 q63) :);
       have q65 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q33) q64 :); (Mist.Rule.bridge_pn q2 q3 false q27 (Classical.byContradiction q32) q65 :) :);
       (Tropic.Lin.finish Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3
                                        (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3))
          fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7))
          (Real.log q8)) fun h => Real.log q8))) }) true q5 true (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q62) 0 (@Tropic.checked _ _ _ 23 rfl rfl)
          (Mist.Rule.bridge_s q2 q3 false q27 q67) :)
     exact Classical.byContradiction q69)
  close p := by
    rw [Pi.mul_apply, Pi.mul_apply,
      show ∀ a b c d : ℂ, a*b-c*d = (a-c)*b+c*(b-d) by intros; ring]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := f (false, false)
     let q3 := (f p - q2) * g p
     let q4 := q2 * (g p - g (false, false))
     let q5 := DFunLike.coe (World.v w) (q3 + q4)
     let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q5) (Real.log r)
     let q7 := DFunLike.coe (World.v w) (f p - q2)
     let q8 := DFunLike.coe (World.v w) (g p)
     let q9 := DFunLike.coe (World.v w) q3
     let q10 : ℝ := Tropic.Op.mul Mist.kit q7 q8
     let q11 := DFunLike.coe (World.v w) (g p - g (false, false))
     let q12 := DFunLike.coe (World.v w) q2
     let q13 := DFunLike.coe (World.v w) q4
     let q14 : ℝ := Tropic.Op.mul Mist.kit q12 q11
     let q15 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h => Real.log q5)
                                              (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) fun h => Real.log q7))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
                                              (Real.log q8) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Real.log q8)) (Tropic.fork Mist.kit 8 (fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9)) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q8))))) (Tropic.fork Mist.kit 15
       (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q8)) (Real.log q10)) fun h => Real.log q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q11) (Real.log r)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit (Real.log q12) (Real.log (Tropic.Step.one Mist.kit))))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h =>
       Real.log q12) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q5)) fun h => Real.log q13)) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q11))
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q11)) (Real.log q14)) fun h => Real.log q14)))) }
     have q16 := Tropic.spot_intro Mist.kit q15 1 (Real.log r) 27 rfl rfl
     have q17 := Tropic.spot_intro Mist.kit q15 2 (Real.log q5) 27 rfl rfl
     have q18 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log r)
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 0 q6 27 rfl rfl) _ _ q16 _ _ q17 q18
     have q20 := Tropic.spot_intro Mist.kit q15 3 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log r)) 27 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit q15 4 (Real.log q7) 27 rfl rfl
     have q22 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log r)
     have q23 := Tropic.spot_intro Mist.kit q15 6 (Real.log (Tropic.Step.one Mist.kit)) 27 rfl rfl
     have q24 := Tropic.spot_intro Mist.kit q15 7 (Real.log q8) 27 rfl rfl
     have q25 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log (Tropic.Step.one Mist.kit))
     have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q15 5 _ 27 rfl rfl) _ _ q23 _ _ q24 q25
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q16 _ _ q21 q22) _ q26
     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q27
     have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q15 _ _ (@Tropic.spot_intro _ q15 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q15 12 _ 27 rfl rfl) (@Mist.Rule.eq_log q9 q10 (@Mist.Abs.mul _ _ _ _ _)))
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q15 _ (@Tropic.Lin.radd _ q15 _ _ (@Tropic.spot_intro _ q15 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q15 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q15 10 _ 27 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q29
     have q31 := Tropic.spot_intro Mist.kit q15 8 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9)) 27 rfl rfl
     have q32 := Tropic.spot_intro Mist.kit q15 9 (Real.log q9) 27 rfl rfl
     have q33 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q9)
     have q34 := Tropic.Lin.radd _ _ _ _ q21 _ _ q24 _ _ (@Tropic.spot_intro _ q15 10 _ 27 rfl rfl) rfl
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q17 q33) _ q34
     have q36 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q30)
     have q42 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 r)) (Tropic.Op.leSub Mist.kit q11 r) (Small.close (toSmall hg) p)
     have q43 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (g p - g (false, false))
     have q45 := fun (q41 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_np q11 r true q42 q41 (And.left q43)
     have q47 := Tropic.spot_intro Mist.kit q15 13 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log r)) 27 rfl rfl
     have q48 := Tropic.spot_intro Mist.kit q15 14 (Real.log q11) 27 rfl rfl
     have q49 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log r)
     have q50 := Tropic.spot_intro Mist.kit q15 15 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log (Tropic.Step.one Mist.kit))) 27 rfl rfl
     have q51 := Tropic.spot_intro Mist.kit q15 16 (Real.log q12) 27 rfl rfl
     have q52 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log (Tropic.Step.one Mist.kit))
     have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q16 _ _ q48 q49) _ (Tropic.Lin.radd _ _ _ _ q50 _ _ q23 _ _ q51 q52)
     have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q53
     have q55 := Tropic.spot_intro Mist.kit q15 17 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q5)) 27 rfl rfl
     have q56 := Tropic.spot_intro Mist.kit q15 18 (Real.log q13) 27 rfl rfl
     have q57 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q5)
     have q58 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q55 _ _ q17 _ _ q56 q57)
     have q59 := Tropic.Lin.radd _ _ _ _ q51 _ _ q48 _ _ (@Tropic.spot_intro _ q15 19 _ 27 rfl rfl) rfl
     have q60 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q15 _ _ q56 _ _ (@Tropic.spot_intro _ q15 21 _ 27 rfl rfl) (@Mist.Rule.eq_log q13 q14 (@Mist.Abs.mul _ _ _ q2 _)))
     have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q15 _ (@Tropic.Lin.radd _ q15 _ _ (@Tropic.spot_intro _ q15 20 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q15 21 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q15 19 _ 27 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q60
     have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q58 _ q59) _ q61
     have q63 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q62)
     have q67 := @Mist.Abs.mul ℂ Complex.instField (World.v w) q2 (g p - g (false, false))
     have q73 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
     have q80 := Tropic.Op.leSub Mist.kit q12 (Tropic.Step.one Mist.kit)
     have q81 := @Iff.mp (q12 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 (Tropic.Step.one Mist.kit))) q80 (Small.base (toSmall hf) (false, false))
     have q108 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f p - q2) (g p)
     have q113 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 r)) (Tropic.Op.leSub Mist.kit q7 r) (Small.close (toSmall hf) p)
     have q122 := Tropic.Op.leSub Mist.kit q8 (Tropic.Step.one Mist.kit)
     have q123 := @Iff.mp (q8 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 (Tropic.Step.one Mist.kit))) q122 (Small.base (toSmall hg) p)
     have q148 := fun (q1 : ¬q5 ≤ r) => have q40 := (fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 r)) => have q39 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 r))
       (Tropic.Op.leSub Mist.kit q5 r) q38 :); (q1 q39 :) :); have q66 := (Mist.Rule.bridge_pn q5 r false q40 (Classical.byContradiction q45) :); have q106 := (fun (q46 : ¬DFunLike.coe (World.v w) (q3 + q4) ≤ q9) => have q65 := (@Iff.mp _
       (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q13 q5)) (Tropic.Op.eqSub Mist.kit q13 q5) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ q3 q4 qi1)) q46) :); have q71 := (fun
       (q64 : Tropic.Good Mist.kit true true q11) => have q68 := (Tropic.Step.prod_sign _ q12 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) q64 :); have q69 := (@Iff.mpr (Tropic.Good Mist.kit true true q13)
       (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q67) q68 :); (Mist.Rule.bridge_np q13 q5 false (Tropic.Step.of_zero _ _ false q65) q66 q69 :) :); have q72 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q47
       (Mist.Rule.bridge_lr q11 r false q42 q71) :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))
       (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q23 q73) :); have q79 := (fun (q75 : Tropic.Good Mist.kit true true q12) => have q76 := (Tropic.Step.prod_sign Mist.kit q12 q11 q14 (@Eq.refl ℝ q14) true false q75 (And.left q43) :);
       have q77 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q67) q76 :); (Mist.Rule.bridge_np q13 q5 false (Tropic.Step.of_zero _ _ false q65) q66 q77 :) :);
       have q82 := (Mist.Rule.bridge_lr q12 (Tropic.Step.one Mist.kit) false q81 q79 :); have q87 := (fun (q83 : Tropic.Good Mist.kit false false q12) => have q84 := (Tropic.Step.prod_sign Mist.kit q12 q11 q14 (@Eq.refl ℝ q14) true false
       (Tropic.Step.of_zero Mist.kit q12 true q83) (And.left q43) :); have q85 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q67) q84 :); (Mist.Rule.bridge_np q13 q5 false
       (Tropic.Step.of_zero _ _ false q65) q66 q85 :) :); have q92 := (fun (q88 : Tropic.Good Mist.kit false false q11) => have q89 := (Tropic.Step.prod_sign _ q12 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2))
       (Tropic.Step.of_zero Mist.kit q11 true q88) :); have q90 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q67) q89 :); (Mist.Rule.bridge_np q13 q5 false
       (Tropic.Step.of_zero _ _ false q65) q66 q90 :) :); have q93 := (Tropic.Step.prod_nz Mist.kit q12 q11 q14 rfl q87 q92 :); have q94 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12)
       (Real.log q11)) (Real.log q14)) false (Mist.Rule.log_mul _ _ _ rfl q93) :); have q95 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q15 20 _ 27 rfl rfl) q94 :); have q96 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q5)) false (Mist.Rule.bridge_eq _ _ q65) :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q55 q96) (Tropic.Pack.spot
       (Nat.pow 27 20)) q95 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q50 q82) _ q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q63 _ q74) _ q98 :); have q104 := (fun (q100 : Tropic.Good Mist.kit true true r) => have q101 := (Tropic.Step.prod_sign Mist.kit q12 q11 q14 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q2))
       (Mist.Rule.bridge_nn q11 r true q42 q100) :); have q102 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q67) q101 :); (Mist.Rule.bridge_np q13 q5 false
       (Tropic.Step.of_zero _ _ false q65) q66 q102 :) :); (Tropic.Lin.finish Mist.kit q15 true q6 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro Mist.kit q15 0 q6 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot
       (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 20))))) q99 0 (@Tropic.checked _ q15 _ 27 rfl rfl)
       (Mist.Rule.bridge_s q5 r false q40 q104) :) :); have q107 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q9)) (Tropic.Op.leSub Mist.kit q5 q9) (Classical.byContradiction q106) :); have q112 := (fun
       (q37 : Tropic.Good Mist.kit true true q7) => have q109 := (Tropic.Step.prod_sign _ _ q8 q10 rfl _ false q37 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q110 := (@Iff.mpr (Tropic.Good Mist.kit true true q9)
       (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q108) q109 :); (Mist.Rule.bridge_pn q5 r false q40 (Classical.byContradiction q45) (Mist.Rule.bridge_nn q5 q9 true q107 q110) :) :);
       have q114 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q20 (Mist.Rule.bridge_lr q7 r false q113 q112) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q114 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q23 q73) :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q36) _ q115 :); have q121 := (fun
       (q117 : Tropic.Good Mist.kit true true q8) => have q118 := (Tropic.Step.prod_sign _ q7 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q117 :); have q119 := (@Iff.mpr (Tropic.Good Mist.kit true true q9)
       (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q108) q118 :); (Mist.Rule.bridge_pn q5 r false q40 (Classical.byContradiction q45) (Mist.Rule.bridge_nn q5 q9 true q107 q119) :) :);
       have q124 := (Mist.Rule.bridge_lr q8 (Tropic.Step.one Mist.kit) false q123 q121 :); have q125 := (Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q15 5 _ 27 rfl rfl) q124 :); have q130 := (fun
       (q126 : Tropic.Good Mist.kit false false q7) => have q127 := (Tropic.Step.prod_sign _ _ q8 q10 rfl _ false (Tropic.Step.of_zero Mist.kit q7 true q126) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q128 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q108) q127 :); (Mist.Rule.bridge_pn q5 r false q40 (Classical.byContradiction q45) (Mist.Rule.bridge_nn q5 q9 true q107 q128) :) :);
       have q135 := (fun (q131 : Tropic.Good Mist.kit false false q8) => have q132 := (Tropic.Step.prod_sign _ q7 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q8 true q131) :);
       have q133 := (@Iff.mpr (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q108) q132 :); (Mist.Rule.bridge_pn q5 r false q40 (Classical.byContradiction q45)
       (Mist.Rule.bridge_nn q5 q9 true q107 q133) :) :); have q136 := (Tropic.Step.prod_nz Mist.kit q7 q8 q10 rfl q130 q135 :); have q137 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
       (Real.log q8)) (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q136) :); have q138 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q15 11 _ 27 rfl rfl) q137 :); have q139 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q31
       (Mist.Rule.bridge_lr q5 q9 false q107 q66) :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q139 (Tropic.Pack.spot (Nat.pow 27 11)) q138 :); have q141 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q125 _ q140 :); have q146 := (fun (q142 : Tropic.Good Mist.kit true true r) => have q143 := (Tropic.Step.prod_sign Mist.kit q7 q8 q10 rfl true false
       (Mist.Rule.bridge_nn q7 r true q113 q142) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q144 := (@Iff.mpr (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q108) q143 :);
       (Mist.Rule.bridge_pn q5 r false q40 (Classical.byContradiction q45) (Mist.Rule.bridge_nn q5 q9 true q107 q144) :) :);
       (Tropic.Lin.finish Mist.kit q15 true q6 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
          (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 27 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q141) 0 (@Tropic.checked _ q15 _ 27 rfl rfl)
          (Mist.Rule.bridge_s q5 r false q40 q146) :)
     exact Classical.byContradiction q148)
  mixed := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (World.v w) (diff (f * g))
     let q3 : ℝ := Tropic.Op.pow Mist.kit r 2
     let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
     let q5 := DFunLike.coe (World.v w) (diff g)
     let q6 := (false, false)
     let q7 := DFunLike.coe (World.v w) (f q6)
     let q8 := DFunLike.coe (World.v w) (f q6 * diff g)
     let q9 : ℝ := Tropic.Op.mul Mist.kit q7 q5
     let q10 := diff (f * g) - f q6 * diff g
     let q11 := DFunLike.coe (World.v w) (q10 - g q6 * diff f)
     let q12 := DFunLike.coe (World.v w) q10
     let q13 := DFunLike.coe (World.v w) (diff f)
     let q14 := DFunLike.coe (World.v w) (g q6)
     let q15 := DFunLike.coe (World.v w) (g q6 * diff f)
     let q16 : ℝ := Tropic.Op.mul Mist.kit q14 q13
     let q17 : (Tropic.Basis Mist.kit) := { base := 31, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                              Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q7)
                                              (Real.log (Tropic.Step.one Mist.kit))))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q8))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q5))
                                              (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q5)) (Real.log q9)) fun h => Real.log q9)))) (Tropic.fork Mist.kit 19
       (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q3)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q12)))
       (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q2)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q3)) fun h =>
       Real.log q13))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 21 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit
       (Real.log q12) (Real.log q15))) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Real.log q15) fun h => Tropic.Op.add Mist.kit (Real.log q14) (Real.log q13)) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q14) (Real.log q13)) (Real.log q16)) fun h => Real.log q16)))) }
     have q18 := Tropic.spot_intro Mist.kit q17 1 (Real.log q3) 31 rfl rfl
     have q19 := Tropic.spot_intro Mist.kit q17 2 (Real.log q2) 31 rfl rfl
     have q20 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 0 q4 31 rfl rfl) _ _ q18 _ _ q19 q20
     have q22 := Tropic.spot_intro Mist.kit q17 4 (Real.log q5) 31 rfl rfl
     have q23 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q3)
     have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q17 3 _ 31 rfl rfl) _ _ q18 _ _ q22 q23
     have q25 := Tropic.spot_intro Mist.kit q17 6 (Real.log (Tropic.Step.one Mist.kit)) 31 rfl rfl
     have q26 := Tropic.spot_intro Mist.kit q17 5 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log (Tropic.Step.one Mist.kit))) 31 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit q17 7 (Real.log q7) 31 rfl rfl
     have q28 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log (Tropic.Step.one Mist.kit))
     have q29 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q25 _ _ q27 q28)
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q29
     have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q17 _ _ (@Tropic.spot_intro _ q17 9 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ q17 12 _ 31 rfl rfl) (@Mist.Rule.eq_log q8 q9 (@Mist.Abs.mul _ _ _ _ _)))
     have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ q17 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ q17 10 _ 31 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q31
     have q33 := Tropic.spot_intro Mist.kit q17 8 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q8)) 31 rfl rfl
     have q34 := Tropic.spot_intro Mist.kit q17 9 (Real.log q8) 31 rfl rfl
     have q35 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q8)
     have q36 := Tropic.Lin.radd _ _ _ _ q27 _ _ q22 _ _ (@Tropic.spot_intro _ q17 10 _ 31 rfl rfl) rfl
     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q34 _ _ q19 q35) _ q36
     have q38 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q32)
     have q44 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q3)) (Tropic.Op.leSub Mist.kit q5 q3) (mixed hg)
     have q45 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (diff g)
     have q47 := fun (q43 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q5 q3 true q44 q43 (And.left q45)
     have q49 := Tropic.spot_intro Mist.kit q17 19 (Real.log q13) 31 rfl rfl
     have q50 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q3)
     have q51 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q17 18 _ 31 rfl rfl) _ _ q18 _ _ q49 q50
     have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q51
     have q53 := Tropic.spot_intro Mist.kit q17 20 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log (Tropic.Step.one Mist.kit))) 31 rfl rfl
     have q54 := Tropic.spot_intro Mist.kit q17 21 (Real.log q14) 31 rfl rfl
     have q55 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log (Tropic.Step.one Mist.kit))
     have q56 := Tropic.spot_intro Mist.kit q17 22 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q15)) 31 rfl rfl
     have q57 := Tropic.spot_intro Mist.kit q17 23 (Real.log q15) 31 rfl rfl
     have q58 := Tropic.spot_intro Mist.kit q17 16 (Real.log q12) 31 rfl rfl
     have q59 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q15)
     have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q53 _ _ q25 _ _ q54 q55) _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q57 _ _ q58 q59)
     have q61 := Tropic.spot_intro Mist.kit q17 17 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q2)) 31 rfl rfl
     have q62 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q2)
     have q63 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q19 _ _ q58 q62)
     have q64 := Tropic.Lin.radd _ _ _ _ q54 _ _ q49 _ _ (@Tropic.spot_intro _ q17 24 _ 31 rfl rfl) rfl
     have q65 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q17 _ _ q57 _ _ (@Tropic.spot_intro _ q17 26 _ 31 rfl rfl) (@Mist.Rule.eq_log q15 q16 (@Mist.Abs.mul _ _ _ _ _)))
     have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 25 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ q17 26 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ q17 24 _ 31 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q65
     have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q63 _ q64) _ q66
     have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q60) _ q67
     have q74 := Tropic.spot_intro Mist.kit q17 15 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q12)) 31 rfl rfl
     have q75 := Tropic.spot_intro Mist.kit q17 14 (Real.log q11) 31 rfl rfl
     have q76 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q12)
     have q77 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q74 _ _ q58 _ _ q75 q76)
     have q78 := Tropic.spot_intro Mist.kit q17 13 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q3)) 31 rfl rfl
     have q79 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q3)
     have q80 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (Tropic.Lin.radd _ _ _ _ q78 _ _ q18 _ _ q75 q79)
     have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q63)
     have q86 := @Small.leibniz _ _ _ _ qi1 (toSmall hf) (toSmall hg)
     have q87 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q3)) (Tropic.Op.leSub Mist.kit q11 q3) q86
     have q99 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (g q6) (diff f)
     have q104 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q3)) (Tropic.Op.leSub Mist.kit q13 q3) (mixed hf)
     have q106 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
     have q114 := Tropic.Op.leSub Mist.kit q14 (Tropic.Step.one Mist.kit)
     have q115 := @Iff.mp (q14 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 (Tropic.Step.one Mist.kit))) q114 (Small.base (toSmall hg) q6)
     have q142 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f q6) (diff g)
     have q155 := Tropic.Op.leSub Mist.kit q7 (Tropic.Step.one Mist.kit)
     have q156 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 (Tropic.Step.one Mist.kit))) q155 (Small.base (toSmall hf) q6)
     have q180 := fun (q1 : (¬q2 ≤ r ^ 2 :)) => have q42 := (fun (q40 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q41 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
       (Tropic.Op.leSub Mist.kit q2 q3) q40 :); (q1 q41 :) :); have q72 := (Mist.Rule.bridge_pn q2 q3 false q42 (Classical.byContradiction q47) :); have q140 := (fun (q48 : ¬DFunLike.coe (World.v w) (diff (f * g)) ≤ q8) =>
       have q70 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q48 :); have q71 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q12 q2))
       (Tropic.Op.eqSub Mist.kit q12 q2) q70 :); have q84 := (Mist.Rule.bridge_np q12 q2 false (Tropic.Step.of_zero _ _ false q71) q72 :); have q91 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q2)) false
       (Mist.Rule.bridge_eq _ _ q71) :); have q97 := (fun (q73 : ¬q12 ≤ q15) => have q82 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ q10 _ qi1))) q73 :); have q83 := (@Iff.mp _
       (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q11 q12)) (Tropic.Op.eqSub Mist.kit q11 q12) q82 :); have q85 := (Mist.Rule.bridge_np q11 q12 false (Tropic.Step.of_zero _ _ false q83) q84 :);
       have q88 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q78 (Mist.Rule.bridge_lr q11 q3 false q87 q85) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q81) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 13))) q88 :); have q90 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q12)) false (Mist.Rule.bridge_eq _ _ q83) :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 31 15)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q74 q90) (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q61 q91) :); have q95 := (fun (q93 : Tropic.Good Mist.kit true true q3) =>
       Mist.Rule.bridge_np q11 q12 false (Tropic.Step.of_zero _ _ false q83) q84 (Mist.Rule.bridge_nn q11 q3 true q87 q93) :); (Tropic.Lin.finish Mist.kit q17 true q4 true (Tropic.Pack.spot (Nat.pow 31 0))
       (Tropic.spot_intro Mist.kit q17 0 q4 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot
       (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0 (@Tropic.checked _ q17 _ 31 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q42 q95) :) :);
       have q98 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q15)) (Tropic.Op.leSub Mist.kit q12 q15) (Classical.byContradiction q97) :); have q103 := (fun (q69 : Tropic.Good Mist.kit true true q13) =>
       have q100 := (Tropic.Step.prod_sign _ q14 _ q16 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q69 :); have q101 := (@Iff.mpr (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q16)
       (Mist.Rule.eq_sign _ _ true q99) q100 :); (Mist.Rule.bridge_np q12 q2 false (Tropic.Step.of_zero _ _ false q71) q72 (Mist.Rule.bridge_nn q12 q15 true q98 q101) :) :); have q105 := (Tropic.Lin.ofGood _ _ true q4 true _ _
       (@Tropic.spot_intro _ q17 18 _ 31 rfl rfl) (Mist.Rule.bridge_lr q13 q3 false q104 q103) :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))) q105 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q25 q106) :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q68) _ q107 :); have q113 := (fun (q109 : Tropic.Good Mist.kit true true q14) =>
       have q110 := (Tropic.Step.prod_sign _ _ q13 q16 rfl _ false q109 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q111 := (@Iff.mpr (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q16)
       (Mist.Rule.eq_sign _ _ true q99) q110 :); (Mist.Rule.bridge_np q12 q2 false (Tropic.Step.of_zero _ _ false q71) q72 (Mist.Rule.bridge_nn q12 q15 true q98 q111) :) :); have q116 := (Mist.Rule.bridge_lr q14
       (Tropic.Step.one Mist.kit) false q115 q113 :); have q117 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q56 (Mist.Rule.bridge_lr q12 q15 false q98 q84) :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 20))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q53 q116) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) q117 :); have q123 := (fun (q119 : Tropic.Good Mist.kit false false q14) =>
       have q120 := (Tropic.Step.prod_sign _ _ q13 q16 rfl _ false (Tropic.Step.of_zero Mist.kit q14 true q119) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q121 := (@Iff.mpr (Tropic.Good Mist.kit true true q15)
       (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q99) q120 :); (Mist.Rule.bridge_np q12 q2 false (Tropic.Step.of_zero _ _ false q71) q72 (Mist.Rule.bridge_nn q12 q15 true q98 q121) :) :); have q128 := (fun
       (q124 : Tropic.Good Mist.kit false false q13) => have q125 := (Tropic.Step.prod_sign _ q14 _ q16 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q13 true q124) :); have q126 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q99) q125 :); (Mist.Rule.bridge_np q12 q2 false (Tropic.Step.of_zero _ _ false q71) q72
       (Mist.Rule.bridge_nn q12 q15 true q98 q126) :) :); have q129 := (Tropic.Step.prod_nz Mist.kit q14 q13 q16 rfl q123 q128 :); have q130 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q14)
       (Real.log q13)) (Real.log q16)) false (Mist.Rule.log_mul _ _ _ rfl q129) :); have q131 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q17 25 _ 31 rfl rfl) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 31 17)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q61 q91) (Tropic.Pack.spot (Nat.pow 31 25)) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ q108 _ (Tropic.Lin.plus _ _ _ _ _ q118 _ q132) :); have q138 := (fun
       (q134 : Tropic.Good Mist.kit true true q3) => have q135 := (Tropic.Step.prod_sign Mist.kit q14 q13 q16 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q13 q3 true q104 q134) :); have q136 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q99) q135 :); (Mist.Rule.bridge_np q12 q2 false (Tropic.Step.of_zero _ _ false q71) q72
       (Mist.Rule.bridge_nn q12 q15 true q98 q136) :) :); (Tropic.Lin.finish Mist.kit q17 true q4 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro Mist.kit q17 0 q4 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20))
       (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 25))))) q133 0
       (@Tropic.checked _ q17 _ 31 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q42 q138) :) :); have q141 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q8)) (Tropic.Op.leSub Mist.kit q2 q8)
       (Classical.byContradiction q140) :); have q146 := (fun (q39 : Tropic.Good Mist.kit true true q5) => have q143 := (Tropic.Step.prod_sign _ q7 _ q9 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q39 :); have q144 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q142) q143 :); (Mist.Rule.bridge_pn q2 q3 false q42 (Classical.byContradiction q47) (Mist.Rule.bridge_nn q2 q8 true q141 q144) :) :);
       have q147 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q17 3 _ 31 rfl rfl) (Mist.Rule.bridge_lr q5 q3 false q44 q146) :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 3))) q147 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q25 q106) :); have q149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q38) _ q148 :); have q154 := (fun
       (q150 : Tropic.Good Mist.kit true true q7) => have q151 := (Tropic.Step.prod_sign Mist.kit q7 q5 q9 (@Eq.refl ℝ q9) true false q150 (And.left q45) :); have q152 := (@Iff.mpr (Tropic.Good Mist.kit true true q8)
       (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q142) q151 :); (Mist.Rule.bridge_pn q2 q3 false q42 (Classical.byContradiction q47) (Mist.Rule.bridge_nn q2 q8 true q141 q152) :) :);
       have q157 := (Mist.Rule.bridge_lr q7 (Tropic.Step.one Mist.kit) false q156 q154 :); have q162 := (fun (q158 : Tropic.Good Mist.kit false false q7) => have q159 := (Tropic.Step.prod_sign Mist.kit q7 q5 q9 (@Eq.refl ℝ q9) true false
       (Tropic.Step.of_zero Mist.kit q7 true q158) (And.left q45) :); have q160 := (@Iff.mpr (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q142) q159 :);
       (Mist.Rule.bridge_pn q2 q3 false q42 (Classical.byContradiction q47) (Mist.Rule.bridge_nn q2 q8 true q141 q160) :) :); have q167 := (fun (q163 : Tropic.Good Mist.kit false false q5) =>
       have q164 := (Tropic.Step.prod_sign _ q7 _ q9 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q5 true q163) :); have q165 := (@Iff.mpr (Tropic.Good Mist.kit true true q8)
       (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q142) q164 :); (Mist.Rule.bridge_pn q2 q3 false q42 (Classical.byContradiction q47) (Mist.Rule.bridge_nn q2 q8 true q141 q165) :) :);
       have q168 := (Tropic.Step.prod_nz Mist.kit q7 q5 q9 rfl q162 q167 :); have q169 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q5)) (Real.log q9)) false
       (Mist.Rule.log_mul _ _ _ rfl q168) :); have q170 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q17 11 _ 31 rfl rfl) q169 :); have q171 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q33
       (Mist.Rule.bridge_lr q2 q8 false q141 q72) :); have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q171 (Tropic.Pack.spot (Nat.pow 31 11)) q170 :); have q173 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q26 q157) _ q172 :); have q178 := (fun (q174 : Tropic.Good Mist.kit true true q3) =>
       have q175 := (Tropic.Step.prod_sign Mist.kit q7 q5 q9 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q5 q3 true q44 q174) :); have q176 := (@Iff.mpr (Tropic.Good Mist.kit true true q8)
       (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q142) q175 :); (Mist.Rule.bridge_pn q2 q3 false q42 (Classical.byContradiction q47) (Mist.Rule.bridge_nn q2 q8 true q141 q176) :) :);
       (Tropic.Lin.finish Mist.kit q17 true q4 true (Tropic.Pack.spot (Nat.pow 31 0)) (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
          (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q173) 0 (@Tropic.checked _ q17 _ 31 rfl rfl)
          (Mist.Rule.bridge_s q2 q3 false q42 q178) :)
     exact Classical.byContradiction q180)

lemma Small.cancel (hf : Small w r f) (hg : Flat w r g) (hu : w.v (g (false,false)) = 1)
    (h : Flat w r (f*g)) : Flat w r f :=
  ⟨hf, by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           let q2 := DFunLike.coe (World.v w) (diff f)
           let q3 : ℝ := Tropic.Op.pow Mist.kit r 2
           have q4 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
           let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
           let q6 := diff (f * g)
           let q7 := (false, false)
           let q8 := f q7 * diff g
           let q9 := q6 - q8
           let q10 := g q7 * diff f
           let q11 := DFunLike.coe (World.v w) (q9 - q10)
           let q12 := DFunLike.coe (World.v w) (g q7)
           let q13 := DFunLike.coe (World.v w) q10
           let q14 : ℝ := Tropic.Op.mul Mist.kit q12 q2
           let q15 := DFunLike.coe (World.v w) (f q7)
           let q16 := DFunLike.coe (World.v w) (diff g)
           let q17 := DFunLike.coe (World.v w) q9
           let q18 := DFunLike.coe (World.v w) q8
           let q19 : ℝ := Tropic.Op.mul Mist.kit q15 q16
           let q20 := DFunLike.coe (World.v w) q6
           let q21 : (Tropic.Basis Mist.kit) := { base := 41, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                    Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q3)) (Tropic.fork Mist.kit 4 (fun h => Real.log q11) fun h => Real.log q12)))
                                                    (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q11))
                                                    fun h => Real.log q13)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit
                                                    (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q2)) (Real.log q14)) (Tropic.fork Mist.kit 11 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log
                                                    (Tropic.Step.one Mist.kit)))))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Real.log q15) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit
             (Real.log q16) (Real.log q3)) fun h => Real.log q16)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q13)) (Tropic.fork Mist.kit 17 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit
             (Real.log q18) (Real.log q17)))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Real.log q18) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
             (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q16)) (Real.log q19))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Real.log q19) fun h => Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q3))
             (Tropic.fork Mist.kit 24 (fun h => Real.log q20) fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q20))))) }
           have q22 := Tropic.spot_intro Mist.kit q21 1 (Real.log q3) 41 rfl rfl
           have q23 := Tropic.spot_intro Mist.kit q21 2 (Real.log q2) 41 rfl rfl
           have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 0 q5 41 rfl rfl) _ _ q22 _ _ q23 q4
           have q25 := Tropic.spot_intro Mist.kit q21 3 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q3)) 41 rfl rfl
           have q26 := Tropic.spot_intro Mist.kit q21 4 (Real.log q11) 41 rfl rfl
           have q27 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q3)
           have q28 := Tropic.spot_intro Mist.kit q21 6 (Real.log (Tropic.Step.one Mist.kit)) 41 rfl rfl
           have q29 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q21 5 _ 41 rfl rfl) _ _ q28 (Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) hu)
           have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q22 _ _ q26 q27) _ q29
           have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q30
           have q32 := Tropic.spot_intro Mist.kit q21 7 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q11)) 41 rfl rfl
           have q33 := Tropic.spot_intro Mist.kit q21 8 (Real.log q13) 41 rfl rfl
           have q34 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q11)
           have q35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 5 _ 41 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro _ q21 9 _ 41 rfl rfl) rfl)
           have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q26 _ _ q33 q34) _ q35
           have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 10 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ q21 11 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ q21 9 _ 41 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
             (@Tropic.Lin.req _ q21 _ _ q33 _ _ (@Tropic.spot_intro _ q21 11 _ 41 rfl rfl) (@Mist.Rule.eq_log q13 q14 (@Mist.Abs.mul _ _ _ _ _)))
           have q38 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
           have q41 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true hu
           have q43 := fun (q40 : Tropic.Good Mist.kit false false q12) => have q42 := (@Iff.mp (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q41
             (Tropic.Step.of_zero Mist.kit q12 true q40) :); (Tropic.Step.pos_one _ q42 :)
           have q49 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q3)) (Tropic.Op.leSub Mist.kit q16 q3) (Flat.mixed hg)
           have q50 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (diff g)
           have q52 := fun (q48 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q16 q3 true q49 q48 (And.left q50)
           have q55 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (g q7) (diff f)
           have q57 := Tropic.spot_intro Mist.kit q21 23 (Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q3)) 41 rfl rfl
           have q58 := Tropic.spot_intro Mist.kit q21 24 (Real.log q20) 41 rfl rfl
           have q59 := Tropic.Op.subRow Mist.kit (Real.log q20) (Real.log q3)
           have q60 := Tropic.spot_intro Mist.kit q21 16 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q13)) 41 rfl rfl
           have q61 := Tropic.spot_intro Mist.kit q21 17 (Real.log q17) 41 rfl rfl
           have q62 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q13)
           have q63 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q60 _ _ q33 _ _ q61 q62)
           have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q57 _ _ q22 _ _ q58 q59) _ q63
           have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q21 _ (Tropic.Lin.rzNeg _ _ _ q24) _ q29) _ q64
           have q66 := Tropic.spot_intro Mist.kit q21 25 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q20)) 41 rfl rfl
           have q67 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q20)
           have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q66 _ _ q58 _ _ q61 q67) _ q35
           have q69 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q37)
           have q70 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
           have q75 := @Iff.mp (Tropic.Good Mist.kit true false q13) (Tropic.Good Mist.kit true false q14) (Mist.Rule.eq_sign _ _ false q55) (@And.left _ _ (@Mist.Abs.basic _ _ _ q10))
           have q80 := Tropic.spot_intro Mist.kit q21 12 (Tropic.Op.sub Mist.kit (Real.log q15) (Real.log (Tropic.Step.one Mist.kit))) 41 rfl rfl
           have q81 := Tropic.spot_intro Mist.kit q21 13 (Real.log q15) 41 rfl rfl
           have q82 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log (Tropic.Step.one Mist.kit))
           have q83 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.radd _ _ _ _ q80 _ _ q28 _ _ q81 q82)
           have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q83
           have q85 := Tropic.spot_intro Mist.kit q21 18 (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q17)) 41 rfl rfl
           have q86 := Tropic.spot_intro Mist.kit q21 19 (Real.log q18) 41 rfl rfl
           have q87 := Tropic.Op.subRow Mist.kit (Real.log q18) (Real.log q17)
           have q88 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q85 _ _ q61 _ _ q86 q87)
           have q89 := Tropic.spot_intro Mist.kit q21 15 (Real.log q16) 41 rfl rfl
           have q90 := Tropic.Op.subRow Mist.kit (Real.log q16) (Real.log q3)
           have q91 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q21 14 _ 41 rfl rfl) _ _ q22 _ _ q89 q90
           have q92 := Tropic.Lin.rzPlus _ _ _ q91 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q88)
           have q93 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q21 _ _ q86 _ _ (@Tropic.spot_intro _ q21 22 _ 41 rfl rfl) (@Mist.Rule.eq_log q18 q19 (@Mist.Abs.mul _ _ _ _ _)))
           have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q21 _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 21 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ q21 22 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ q21 20 _ 41 rfl rfl)
             (@Tropic.Op.subRow _ _ _))) _ q93
           have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q21 _ _ q81 _ _ q89 _ _ (@Tropic.spot_intro _ q21 20 _ 41 rfl rfl) rfl) _ q94
           have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q21 _ q35 _ q37) _ q95
           have q97 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q84 _ q92) _ q96
           have q101 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f q7) (diff g)
           have q106 := Tropic.Op.leSub Mist.kit q15 (Tropic.Step.one Mist.kit)
           have q107 := @Iff.mp (q15 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 (Tropic.Step.one Mist.kit))) q106 (base hf q7)
           have q120 := Tropic.spot_intro Mist.kit q21 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q2)) (Real.log q14)) 41 rfl rfl
           have q148 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q3)) (Tropic.Op.leSub Mist.kit q20 q3) (Flat.mixed h)
           have q165 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q3)) (Tropic.Op.leSub Mist.kit q11 q3) (@leibniz _ _ _ _ qi1 hf (Flat.toSmall hg))
           have q176 := fun (q1 : (¬q2 ≤ r ^ 2 :)) => have q47 := (fun (q45 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q46 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
             (Tropic.Op.leSub Mist.kit q2 q3) q45 :); (q1 q46 :) :); have q54 := (fun (q44 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q3 false q47 (Classical.byContradiction q52)
             (Tropic.Step.of_zero Mist.kit q2 true q44) :); have q78 := (fun (q74 : Tropic.Good Mist.kit true true q13) => have q76 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14)
             (Mist.Rule.eq_sign _ _ true q55) q74 :); (Tropic.Step.prod_nz Mist.kit q12 q2 q14 rfl q43 q54 (Tropic.Step.sign_zero _ _ q75 q76) :) :); have q121 := (Tropic.Step.prod_nz Mist.kit q12 q2 q14 rfl q43 q54 :);
             have q122 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q2)) (Real.log q14)) true (Mist.Rule.log_mul _ _ _ rfl q121) :); have q160 := (fun (q56 : ¬q13 ≤ DFunLike.coe
             (World.v w) (q9 - q10)) => have q72 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ q9 q10 qi1))) q56 :); have q73 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q17 q13))
             (Tropic.Op.eqSub Mist.kit q17 q13) q72 :); have q100 := (Mist.Rule.bridge_np q17 q13 false (Tropic.Step.of_zero _ _ false q73) q78 :); have q117 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q17)
             (Real.log q13)) false (Mist.Rule.bridge_eq _ _ q73) :); have q144 := (fun (q79 : ¬DFunLike.coe (World.v w) (q6 - q8) ≤ DFunLike.coe (World.v w) q6) => have q99 := (@Iff.mp _ (Tropic.Good Mist.kit false false
             (Tropic.Op.sub Mist.kit q18 q17)) (Tropic.Op.eqSub Mist.kit q18 q17) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ q6 q8 qi1)) q79) :); have q105 := (fun (q98 : Tropic.Good Mist.kit true true q15) =>
             have q102 := (Tropic.Step.prod_sign Mist.kit q15 q16 q19 (@Eq.refl ℝ q19) true false q98 (And.left q50) :); have q103 := (@Iff.mpr (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q19)
             (Mist.Rule.eq_sign _ _ true q101) q102 :); (Mist.Rule.bridge_np q18 q17 false (Tropic.Step.of_zero _ _ false q99) q100 q103 :) :); have q108 := (Mist.Rule.bridge_lr q15 (Tropic.Step.one Mist.kit) false q107 q105 :);
             have q113 := (fun (q109 : Tropic.Good Mist.kit true true q16) => have q110 := (Tropic.Step.prod_sign _ q15 _ q19 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q109 :); have q111 := (@Iff.mpr
             (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q101) q110 :); (Mist.Rule.bridge_np q18 q17 false (Tropic.Step.of_zero _ _ false q99) q100 q111 :) :);
             have q114 := (Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q21 14 _ 41 rfl rfl) (Mist.Rule.bridge_lr q16 q3 false q49 q113) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 41 12))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q80 q108) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q97) _ q115 :);
             have q118 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q17)) false (Mist.Rule.bridge_eq _ _ q99) :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 16))
             (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q60 q117) (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q85 q118) :); have q127 := (fun (q123 : Tropic.Good Mist.kit false false q15) =>
             have q124 := (Tropic.Step.prod_sign Mist.kit q15 q16 q19 (@Eq.refl ℝ q19) true false (Tropic.Step.of_zero Mist.kit q15 true q123) (And.left q50) :); have q125 := (@Iff.mpr (Tropic.Good Mist.kit true true q18)
             (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q101) q124 :); (Mist.Rule.bridge_np q18 q17 false (Tropic.Step.of_zero _ _ false q99) q100 q125 :) :); have q132 := (fun
             (q128 : Tropic.Good Mist.kit false false q16) => have q129 := (Tropic.Step.prod_sign _ q15 _ q19 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q16 true q128) :); have q130 := (@Iff.mpr
             (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q101) q129 :); (Mist.Rule.bridge_np q18 q17 false (Tropic.Step.of_zero _ _ false q99) q100 q130 :) :);
             have q133 := (Tropic.Step.prod_nz Mist.kit q15 q16 q19 rfl q127 q132 :); have q134 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q16)) (Real.log q19)) false
             (Mist.Rule.log_mul _ _ _ rfl q133) :); have q135 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q21 21 _ 41 rfl rfl) q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 41 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q120 q122) (Tropic.Pack.spot (Nat.pow 41 21)) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ q116 _ (Tropic.Lin.plus _ _ _ _ _ q119 _ q136) :); have q142 := (fun
             (q138 : Tropic.Good Mist.kit true true q3) => have q139 := (Tropic.Step.prod_sign Mist.kit q15 q16 q19 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q16 q3 true q49 q138) :);
             have q140 := (@Iff.mpr (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true q101) q139 :); (Mist.Rule.bridge_np q18 q17 false (Tropic.Step.of_zero _ _ false q99) q100 q140 :) :);
             (Tropic.Lin.finish Mist.kit q21 true q5 true (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.spot_intro Mist.kit q21 0 q5 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 41 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))
             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))) (Tropic.Pack.swap
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 41 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20)))) (Tropic.Pack.plus
             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))))) (Tropic.Pack.swap (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))))
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.spot (Nat.pow 41 21))))) q137 0
             (@Tropic.checked _ q21 _ 41 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q47 q142) :) :); have q145 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q20)) (Tropic.Op.leSub Mist.kit q17 q20)
             (Classical.byContradiction q144) :); have q147 := (fun (q71 : Tropic.Good Mist.kit true true q20) => Mist.Rule.bridge_np q17 q13 false (Tropic.Step.of_zero _ _ false q73) q78 (Mist.Rule.bridge_nn q17 q20 true q145 q71) :);
             have q149 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q57 (Mist.Rule.bridge_lr q20 q3 false q148 q147) :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q28 q70)
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 23))) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q69) _ q150 :); have q152 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q66
             (Mist.Rule.bridge_lr q17 q20 false q145 q100) :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 25))) q152 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))
             (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q120 q122) :); have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q60 q117) _ q153 :); have q158 := (fun
             (q155 : Tropic.Good Mist.kit true true q3) => have q156 := (Mist.Rule.bridge_nn q17 q20 true q145 (Mist.Rule.bridge_nn q20 q3 true q148 q155) :); (Mist.Rule.bridge_np q17 q13 false
             (Tropic.Step.of_zero _ _ false q73) q78 q156 :) :); (Tropic.Lin.finish Mist.kit q21 true q5 true (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.spot_intro Mist.kit q21 0 q5 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 23))
             (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 8)))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 25)) (Tropic.Pack.spot (Nat.pow 41 24))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 41 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))))
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))) (Tropic.Pack.plus (Tropic.Pack.spot
             (Nat.pow 41 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 23))))) (Tropic.Pack.plus (Tropic.Pack.spot
             (Nat.pow 41 16)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))))) (Tropic.Lin.plus _ _ _ _ _ q151 _ q154) 0 (@Tropic.checked _ q21 _ 41 rfl rfl)
             (Mist.Rule.bridge_s q2 q3 false q47 q158) :) :); have q161 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q11)) (Tropic.Op.leSub Mist.kit q13 q11) (Classical.byContradiction q160) :);
             have q164 := (fun (q39 : Tropic.Good Mist.kit true true q11) => have q162 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q55)
             (Mist.Rule.bridge_nn q13 q11 true q161 q39) :); (Tropic.Step.prod_nz Mist.kit q12 q2 q14 rfl q43 q54 (Tropic.Step.sign_zero _ _ q75 q162) :) :); have q166 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q25
             (Mist.Rule.bridge_lr q11 q3 false q165 q164) :); have q167 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) q166 :);
             have q168 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q32 (Mist.Rule.bridge_lr q13 q11 false q161 q78) :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) q168 (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q120 q122) :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q28 q70) _ q169 :);
             have q174 := (fun (q171 : Tropic.Good Mist.kit true true q3) => have q172 := (Tropic.Step.sign_zero _ _ q75 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true q55) (@Mist.Rule.bridge_nn q13 q11 _ q161
             (@Mist.Rule.bridge_nn q11 q3 _ q165 q171))) :); (Tropic.Step.prod_nz Mist.kit q12 q2 q14 rfl q43 q54 q172 :) :);
             (Tropic.Lin.finish Mist.kit q21 true q5 true (Tropic.Pack.spot (Nat.pow 41 0)) (@Tropic.spot_intro _ _ 0 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Pack.swap
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 41 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 41 10)))))) (Tropic.Lin.plus _ _ _ _ _ q167 _ q170) 0 (@Tropic.checked _ q21 _ 41 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q47 q174) :)
           exact Classical.byContradiction q176)⟩

private def semiring (w : World) [Mist.Ultra w.v] {r : ℝ} (hr : 0 ≤ r) : Subsemiring Quad where
  carrier := {f | Flat w r f}
  add_mem' := Flat.add
  mul_mem' := Flat.mul
  zero_mem' := flat_const hr (a := 0) (by simp)
  one_mem' := flat_const hr (a := 1) (by simp)

lemma flat_eval (hr : 0 ≤ r) {ι : Type*} (P : MvPolynomial ι ℂ)
    (hc : ∀ d, w.v (P.coeff d) ≤ 1)
    (x : Bool × Bool → ι → ℂ) (hx : ∀ i, Flat w r (fun p => x p i)) :
    Flat w r (fun p => P.eval (x p)) := by
  let S := semiring w hr
  let v i : Quad := fun p => x p i
  let a d : Quad := fun _ => P.coeff d
  have he : (fun p => P.eval (x p)) =
      ∑ d ∈ P.support, a d * ∏ i ∈ d.support, v i ^ d i := by
    funext p
    simp [MvPolynomial.eval_eq, a, v]
  rw [he]
  exact S.sum_mem (fun d _ => S.mul_mem (flat_const hr (hc d))
    (S.prod_mem fun i _ => S.pow_mem (hx i) _))

end SAV.Mixed
