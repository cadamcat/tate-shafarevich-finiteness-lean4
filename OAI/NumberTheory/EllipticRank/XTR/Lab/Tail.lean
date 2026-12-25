-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Metric
import OAI.NumberTheory.RankCircuits.Flags.Hinge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
open NSA Growth HX.Obj HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

theorem tail2_nonneg (X Y : E.Ray) (a) : 0 ≤ X.tail2 Y a := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 0 ≤ Flag.tail (X.val w) (Y.val w) a ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.le (@stat_zero G κ C E) (@stat_tail2 G κ C E X Y a) (id q0))); intro; exact sq_nonneg _

theorem tail2_add (X Y : E.Ray) (a : ℝˢ) (m : G.Mod a) :
    (X + Y).tail2 X (G.res' a m) = Y.tail2 0 (G.res' a m) := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.tail (X.val w + Y.val w) (X.val w) (Scale.res' G a m) ^ 2 = Flag.tail (Y.val w) 0 (Scale.res' G a m) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.same (@stat_tail2 G κ C E (X + Y) X (Scale.res' G a m)) (@stat_tail2 G κ C E Y 0 (Scale.res' G a m)) (id q0))); intro w; 
                    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → max (x + y + a - x) 0 ^ 2 = max (y + a - 0) 0 ^ 2 from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q1 := stageOf (X.val w) (Y.val w)
                        have q2 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) q1
                        have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) q1
                        have q4 := Stage.Eval.tail (Stage.Eval.add q2 q3) q2 (Stage.scalar_rep _ m)
                        have q5 := @Stage.Eval.zero G κ C (E.V w) (X.val w) (Y.val w) q1
                        have q6 := Stage.eq q4 (Stage.Eval.tail q3 q5 (Stage.scalar_rep _ m))
                        exact Stage.finish _ q6 q0))
  intros; congr 2; ring

theorem tail_diff (X Y Z W : E.Ray) (a) :
    (X.tail2 Y a - Z.tail2 W a)^2 ≤
      (2*(X.tail2 Y a + Z.tail2 W a)) * (2*(X.d2 Z + Y.d2 W)) := by
  apply cs_of_quad; intro t
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 2 * t * (Flag.tail (X.val w) (Y.val w) a ^ 2 - Flag.tail (Z.val w) (W.val w) a ^ 2) ≤ t * t * (2 * (Flag.tail (X.val w) (Y.val w) a ^ 2 + Flag.tail (Z.val w) (W.val w) a ^ 2)) + 2 * (Flag.d (X.val w)
     (Z.val w) ^ 2 + Flag.d (Y.val w) (W.val w) ^ 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q2 := Stat.mul (@Stat.add G κ C E _ _ _ _ (@stat_tail2 G κ C E X Y a) (@stat_tail2 G κ C E Z W a)) 2
      have q3 := Stat.mul (@Stat.add G κ C E _ _ _ _ (@stat_d2 G κ C E X Z) (@stat_d2 G κ C E Y W)) 2
      exact Stat.le (@Stat.mul G κ C E _ _ (@Stat.sub G κ C E _ _ _ _ (@stat_tail2 G κ C E X Y a) (@stat_tail2 G κ C E Z W a)) _) (Stat.add (Stat.mul q2 (t * t)) q3) (id q0))); intro i
  have h : |(X i).tail (Y i) a - (Z i).tail (W i) a| ≤ (X i).d (Z i) + (Y i).d (W i) :=
    (X i).finePt.abs_tail_sub ..
  generalize (X i).tail (Y i) a = x at *
  generalize (Z i).tail (W i) a = y at *
  generalize (X i).d (Z i) = z at *
  generalize (Y i).d (W i) = w at *
  have k : (x-y)^2 ≤ (z+w)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [k,sq_nonneg (z-w),sq_nonneg (t*(x+y)-(x-y)),sq_nonneg (t*(x-y))]

theorem Near.tail {p : G.R} {X Y Z W : E.Ray} {a} (x : X ≈ᵣ[p] Z) (y : Y ≈ᵣ[p] W)
    (m : Z.tail2 W a ≼ₐ[p] 1) :
    X.tail2 Y a =ₐ[p] Z.tail2 W a := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := tail2 Z W a
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.two q5
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 := 2 * (Ray.d2 X Z + Ray.d2 Y W)
   let q9 := tail2 X Y a - q2
   let q10 := q9 ^ 2
   let q11 := 2 * (tail2 X Y a + q2)
   let q12 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Ray.d2 Y W) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q9)) (Tropic.fork q5 3 (fun h => q10)
                                      (Tropic.fork q5 4 (fun h => q11) fun h => q8))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q11 * q8) (Tropic.fork q5 7 (fun h => Ray.d2 X Z) fun h => Ray.d2 X Z + Ray.d2 Y W)) (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q10 (q11 * q8)) fun h => q2) (Tropic.fork q5 11 (fun h => tail2 X Y a) fun h => tail2 X Y a + q2))) }
   have q13 := Tropic.spot_intro q5 q12 7 (Ray.d2 X Z) 23 rfl rfl
   have q14 := Tropic.spot_intro q5 q12 0 (Ray.d2 Y W) 23 rfl rfl
   have q15 := Tropic.spot_intro q5 q12 8 (Ray.d2 X Z + Ray.d2 Y W) 23 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (@Eq.refl (Scale.R G) (Ray.d2 X Z + Ray.d2 Y W))
   have q17 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) 2
   have q18 := Tropic.Op.scaleMul q5 2 (Ray.d2 X Z + Ray.d2 Y W) q8 1 2 rfl (Tropic.Op.castRow q5 2)
   have q19 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q12 5 q8 23 rfl rfl) _ _ q15 _ _ q18
   have q20 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
   have q22 := Tropic.spot_intro q5 q12 1 (Tropic.Step.one q5) 23 rfl rfl
   have q26 := Tropic.spot_intro q5 q12 9 (Tropic.Op.sub q5 q10 (q11 * q8)) 23 rfl rfl
   have q27 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q10 (q11 * q8))) (@Tropic.Op.leSub q5 q10 _) (@tail_diff G κ C E X Y Z W a)
   have q28 := Tropic.Lin.ofGood q5 q12 true q10 true (Tropic.Op.sub q5 q10 (q11 * q8)) (Tropic.Pack.spot (Nat.pow 23 9)) q26 q27
   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 p (Tropic.Step.one q5) (Ray.d2 Y W)) (Iff.refl (¬Grow p 1 (Ray.d2 Y W))) y
   have q50 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q9 _ (Tropic.spot_intro q5 q12 2 q9 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 q12 10 q2 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 11 _ 23 rfl rfl)
     (@Tropic.Op.subRow q5 _ q2))) 2
   have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 11 _ 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 q12 10 q2 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q12 12 _ 23 rfl rfl) rfl)) 2
   have q52 := Tropic.spot_intro q5 q12 12 (tail2 X Y a + q2) 23 rfl rfl
   have q53 := Tropic.Op.scaleMul q5 2 (tail2 X Y a + q2) q11 1 2 rfl (Tropic.Op.castRow q5 2)
   have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) _ _ q52 _ _ q53
   have q55 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q54)
   have q70 := Tropic.Lin.ofZero _ _ false q11 _ q55
   have q102 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
   have q104 := fun (q1 : ¬AlmostEq p (tail2 X Y a) q2) => have q33 := (fun (q32 : ¬Tropic.Cmp q5 p (Tropic.Step.one q5) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q36 := (fun (q31 : Tropic.Good q5 true true q10) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q9 q10 1 rfl) (@Tropic.Step.sign_zero q5 q10 (@Tropic.Step.pow_even q5 q9 q10 1 rfl) q31)) :);
     have q38 := (fun (q24 : ¬Tropic.Promo q5 true q10 (q11 * q8)) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q12 6 _ 23 rfl rfl) q24 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q10 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 9 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q12 6 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 3 q10 23 rfl rfl) (@Tropic.Op.subRow q5 q10 _))) _ q29 :); (Tropic.Lin.finish q5 q12 true q10 true (Tropic.Pack.spot (Nat.pow 23 3))
     (Tropic.spot_intro q5 q12 3 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) q30 0 (@Tropic.checked q5 q12 _ 23 rfl rfl) q36 :) :); have q39 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q38) :); have q42 := (fun (q40 : Tropic.Good q5 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q5 q9 q10 1 rfl) q40) :); have q44 := (fun (q23 : Tropic.Good q5 false false q8) => Tropic.Step.cmp_link _ q6 _ _ q39 q42 (@Tropic.Step.prod_right q5 q11 q8 _ rfl q23) :);
     have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q12 2 q9 23 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rootMark q5 p) :); have q46 := (Tropic.Mag.ofUnit _ _ p _
     (@Tropic.Mag.negUnit q5 q12 _ (@Tropic.Mag.ofPow q5 q12 q9 _ (Tropic.spot_intro q5 q12 2 q9 23 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 3 q10 23 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q5 p _ q9 (Classical.byContradiction q33)
     (Tropic.Step.cmp_z _ _ _ _ q34)))) :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.ofUnit q5 q12 p _ (@Tropic.Mag.ofMul q5 q12 q11 _ (@Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) q8 _
     (Tropic.spot_intro q5 q12 5 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 6 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q6 q10 _ q39 q42))) :); have q59 := (fun (q57 : Tropic.Good q5 false false q11) =>
     Tropic.Step.cmp_link _ q6 _ _ q39 q42 (@Tropic.Step.prod_left q5 q11 q8 _ rfl q57) :); have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 p _ (@Tropic.Mag.ofMul q5 q12 q11 _ (Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) q8 _
     (Tropic.spot_intro q5 q12 5 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 6 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q6 q10 _ q39 q42))) _ (@Tropic.Mag.weak q5 q12 p q6 q10 _ (Tropic.spot_intro q5 q12 3 q10 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q12 6 _ 23 rfl rfl) q39 q42 (Tropic.Mag.twoMark q5 p)) :); have q78 := (fun (q21 : Tropic.Cmp q5 q6 q8 (Ray.d2 X Z)) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 5 q8 23 rfl rfl) _ _ q13 q21 q44 (Tropic.Mag.twoMark q5 p) :); have q65 := (fun (q56 : Tropic.Cmp q5 q6 q11 q2) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 10 q2 23 rfl rfl) _ _ q22 m
     (Tropic.Step.cmp_link _ _ _ _ q56 q59) (Tropic.Mag.rootMark q5 p) :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q12 p _ q45 2) _ (Tropic.Mag.plus _ _ _ _ q60 _ q46) :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _
     (@Tropic.Mag.plus q5 q12 p _ q48 _ (@Tropic.Mag.weak q5 q12 p q6 q11 _ (Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 10 q2 23 rfl rfl) q56 q59 (Tropic.Mag.twoMark q5 p))) :);
     have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q22 (@Iff.mp _ _ (@Iff.refl _) x) (Tropic.Step.cmp_link _ _ _ _ q21 q44) _ (Tropic.Mag.plus _ _ _ _ q61 _ q63) (@Tropic.checked q5 q12 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 10 q2 23 rfl rfl) q65 :); have q67 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q66 4 :);
     have q73 := (fun (q49 : ¬Tropic.Cmp q5 q6 q11 q9) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 2 q9 23 rfl rfl) q49 :); have q69 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 23 2)) q68 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q67 _ q69 :); (Tropic.Lin.finish q5 q12 false q11 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) 2) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) 2) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 4) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 23 2)) 2))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q71) 0 (@Tropic.checked q5 q12 _ 23 rfl rfl) q59 :) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 2 q9 23 rfl rfl) (Classical.byContradiction q73) q59 (Tropic.Mag.twoMark q5 p) :); have q75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q12 p q6 q10 _ (Tropic.spot_intro q5 q12 3 q10 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q12 6 _ 23 rfl rfl) q39 q42 (@Tropic.Mag.twoMark q5 p)) _ (Tropic.Mag.plus _ _ _ _ q48 _ q74) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q45 _ q47) _ q75 :);
     have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q22 (@Iff.mp _ _ (@Iff.refl _) x) (Tropic.Step.cmp_link _ _ _ _ q21 q44) _ q76 (@Tropic.checked q5 q12 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
     have q79 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q78) 2 :); have q83 := (fun (q3 : ¬Tropic.Cmp q5 q6 q8 (Ray.d2 Y W)) => have q80 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q3) 2 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ q20 _ (Tropic.Lin.plus _ _ _ _ _ q79 _ q80) :); (Tropic.Lin.finish q5 q12 false q8 false (Tropic.Pack.spot
     (Nat.pow 23 5)) (@Tropic.spot_intro q5 _ 5 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) q81 0 (@Tropic.checked q5 q12 _ 23 rfl rfl) q44 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q83) q44 :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q8 23 rfl rfl) _ _ q14 (Classical.byContradiction q83) q44 (Tropic.Mag.twoMark q5 p) :); have q91 := (fun
     (q87 : Tropic.Cmp q5 q6 q11 q2) => have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q12 p _ q45 2) _ (@Tropic.Mag.plus q5 q12 p _ (@Tropic.Mag.weak q5 q12 p p q2 _ (Tropic.spot_intro q5 q12 10 q2 23 rfl rfl) _ _ q22 m
     (@Tropic.Step.cmp_link q5 q6 q11 q2 q87 q59) (Tropic.Mag.rootMark q5 p)) _ q46) :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q5 q12 p _ q62 _ (@Tropic.Mag.plus q5 q12 p _ q85 _ (@Tropic.Mag.weak q5 q12 p q6 q11 _
     (Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 10 q2 23 rfl rfl) q87 q59 (Tropic.Mag.twoMark q5 p)))) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q22 q34 q84 _ q89
     (@Tropic.checked q5 q12 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 10 q2 23 rfl rfl) q91 :); have q93 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 10)) q92 4 :); have q98 := (fun (q86 : ¬Tropic.Cmp q5 q6 q11 q9) => have q94 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 2 q9 23 rfl rfl) q86 :);
     have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q94 2 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q70 _ (Tropic.Lin.plus _ _ _ _ _ q93 _ q95) :); (Tropic.Lin.finish q5 q12 false q11 false (Tropic.Pack.spot
     (Nat.pow 23 4)) (Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
     (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
     (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 2)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 2))) q96 0 (@Tropic.checked q5 q12 _ 23 rfl rfl) q59 :) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 4 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q9 23 rfl rfl) (Classical.byContradiction q98) q59 (Tropic.Mag.twoMark q5 p) :); have q100 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q12 p q6 q10 _
     (Tropic.spot_intro q5 q12 3 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 6 _ 23 rfl rfl) q39 q42 (Tropic.Mag.twoMark q5 p)) _ (Tropic.Mag.plus _ _ _ _ q85 _ q99) :); have q101 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q45 _ q47) _ q100 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q22 q34 q84 _ q101 q102 :); (Tropic.Mag.finish _ _ q103 :)
   exact Classical.byContradiction q104)

/-- Displacement tail when X is (through p) a sum. -/
theorem displacement {p : G.R} {X Y Z : E.Ray} (e : X ≈ᵣ[p] Y + Z)
    {a : ℝˢ} (b : G.Mod a)
    (m : Z.tail2 0 (G.res a) ≼ₐ[p] 1) :
    X.tail2 Y (G.res a) =ₐ[p] Z.tail2 0 (G.res a) := by
  have k : (Y + Z).tail2 Y (G.res a) = Z.tail2 0 (G.res a) := tail2_add Y Z a b
  rw [←k] at m ⊢; exact e.tail (.refl _) m

end OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
