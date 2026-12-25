-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Moment

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag
variable (X Y Z W : V.Flag)

def bend := (X.mid Y).pair Z - (X.pair Z + Y.pair Z) / 2
theorem legal_bend : Legal (@bend G κ C) := by unfold bend; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app
                                                 (Plot.app (Plot.app (legal_pair J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                 (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_mid J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                 (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                                 (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Scale.legal_div_const 2 J_3) (Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app
  (Plot.app (Plot.app (legal_pair J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_pair J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)))

theorem bend_nonneg : 0 ≤ X.bend Y Z := sub_nonneg.mpr (mid_pair ..)

theorem cat_mid :
    (X.mid Y).d Z ^ 2 + 2 * X.bend Y Z =
      (X.d Z ^ 2 + Y.d Z ^ 2) / 2 - X.d Y ^ 2 / 4 := by
  have n (X : V.Flag) : X.pair X = X.norm^2 := by (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → x * x = x ^ 2 from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q1 := Stage.Eval.pair (@Stage.Eval.x G κ C V X X (stageOf X X)) (@Stage.Eval.x G κ C V X X (stageOf X X))
                                                      have q2 := Stage.Eval.norm (@Stage.Eval.x G κ C V X X (stageOf X X))
                                                      exact Stage.finish _ (Stage.eq q1 q2) q0)); intros; ring
  unfold bend
  rw [d_sq_pair,d_sq_pair,d_sq_pair,n (X.mid Y),mid_norm,n X,n Y]
  ring

theorem bend_le : 4 * X.bend Y Z ≤ X.quadGap Z Y W := by
  have a := Z.d_mid_sq W (X.mid Y)
  rw [d_comm Z (X.mid Y),d_comm W (X.mid Y)] at a
  unfold quadGap; rw [d_comm Z Y,d_comm W X]
  linarith only [a,sq_nonneg ((Z.mid W).d (X.mid Y)),X.cat_mid Y Z,X.d_mid_sq Y W]

theorem bend_trim (g : Bins G) : X.bend Y (g.trim Z) ≤ X.bend Y Z := by
  simp only [bend]
  simp_rw [pair_comm _ (g.trim Z),pair_comm _ Z]
  unfold pair
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), moment (mid X Y) ((Bins.trim g Z).cut t) - moment (mid X Y) (cut 0 t) - (moment X ((Bins.trim g Z).cut t) - moment X (cut 0 t) + (moment Y ((Bins.trim g Z).cut t) - moment Y
     (cut 0 t))) / 2 ≤ moment (mid X Y) (Z.cut t) - moment (mid X Y) (cut 0 t) - (moment X (Z.cut t) - moment X (cut 0 t) + (moment Y (Z.cut t) - moment Y (cut 0 t))) / 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := fun (q1 : Probe) => have q2 := (Plot.app (@legal_moment G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q3 := (@legal_auto _ _ _ (@instAllLegal G κ C V) (mid X Y) q1 :); (Plot.app q2 q3 :)
      have q5 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (lift_layer (Bins.trim g Z) _ q4)
      have q9 := fun (q6 : Probe) => have q7 := (Plot.app (@legal_moment G κ C q6) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q6) :); (Plot.app q7 (@legal_auto _ _ _ (@instAllLegal G κ C V) X q6) :)
      have q10 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (lift_layer (Bins.trim g Z) _ q9)
      have q14 := fun (q11 : Probe) => have q12 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q11 :); (Plot.app (Plot.app (@legal_moment G κ C q11) q12) (@legal_auto _ _ _ (@instAllLegal G κ C V) Y q11) :)
      have q15 := @Piece.integral_add G (density (Bins.trim g Z) (moment X) q9) (density (Bins.trim g Z) (moment Y) q14)
      have q16 := Eq.trans (congr q10 (lift_layer (Bins.trim g Z) _ q14)) (Eq.symm q15)
      have q17 := @congrArg _ (Scale.R G → Scale.R G) _ _ HDiv.hDiv q16
      have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q19 := @Piece.integral_div G (density (Bins.trim g Z) (moment X) q9 + density (Bins.trim g Z) (moment Y) q14) 2
      have q20 := congr q5 (Eq.trans (congrFun' q17 2) (Eq.symm q19))
      have q21 := @Piece.integral_sub G (density (Bins.trim g Z) (moment (mid X Y)) q4) (Piece.div (density (Bins.trim g Z) (moment X) q9 + density (Bins.trim g Z) (moment Y) q14) 2)
      have q22 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (Eq.trans q20 (Eq.symm q21))
      have q23 := @Piece.integral_add G (density Z (moment X) q9) (density Z (moment Y) q14)
      have q24 := Eq.trans (@congr _ _ _ _ _ _ (@congrArg _ _ _ _ _ (@lift_layer G κ C V Z _ q9)) (@lift_layer G κ C V Z _ q14)) (Eq.symm q23)
      have q25 := @congrArg _ (Scale.R G → Scale.R G) _ _ HDiv.hDiv q24
      have q26 := @Piece.integral_div G (density Z (moment X) q9 + density Z (moment Y) q14) 2
      have q27 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (lift_layer Z _ q4)
      have q28 := congr q27 (Eq.trans (congrFun' q25 2) (Eq.symm q26))
      have q29 := @Piece.integral_sub G (density Z (moment (mid X Y)) q4) (Piece.div (density Z (moment X) q9 + density Z (moment Y) q14) 2)
      have q39 := fun (q30 : NSA.Obj.El (fixed ℝ)) => have q31 := (@Piece.sub_val G (density (Bins.trim g Z) (moment (mid X Y)) q4) (Piece.div (density (Bins.trim g Z) (moment X) q9 + density (Bins.trim g Z) (moment Y) q14) 2) q30 :);
        have q32 := (@Piece.div_val G (density (Bins.trim g Z) (moment X) q9 + density (Bins.trim g Z) (moment Y) q14) 2 q30 :); have q33 := (@congrArg _ (Scale.R G) _ ((moment X ((Bins.trim g Z).cut q30) - moment X (cut 0 q30) + (moment Y
        ((Bins.trim g Z).cut q30) - moment Y (cut 0 q30))) / 2) (HSub.hSub (moment (mid X Y) ((Bins.trim g Z).cut q30) - moment (mid X Y) (cut 0 q30))) q32 :); have q34 := (@congrArg _ (Scale.R G → Prop) _ _ LE.le (Eq.trans q31 q33) :);
        have q35 := (@Piece.sub_val G (density Z (moment (mid X Y)) q4) (Piece.div (density Z (moment X) q9 + density Z (moment Y) q14) 2) q30 :); have q36 := (@Piece.div_val G (density Z (moment X) q9 + density Z (moment Y) q14) 2 q30 :);
        have q37 := (@congrArg _ (Scale.R G) _ ((moment X (Z.cut q30) - moment X (cut 0 q30) + (moment Y (Z.cut q30) - moment Y (cut 0 q30))) / 2) (HSub.hSub (moment (mid X Y) (Z.cut q30) - moment (mid X Y) (cut 0 q30))) q36 :);
        (Eq.mpr (id (congr q34 (Eq.trans q35 q37))) (q0 q30) :)
      have q40 := @Piece.Layer.both G (density (Bins.trim g Z) (moment (mid X Y)) q4 - Piece.div (density (Bins.trim g Z) (moment X) q9 + density (Bins.trim g Z) (moment Y) q14) 2) (density Z (moment (mid X Y)) q4 - Piece.div (density Z
        (moment X) q9 + density Z (moment Y) q14) 2) LE.le Piece.Layer.instRuleLeR q39
      exact Eq.mpr (id (congr q22 (Eq.trans q28 (Eq.symm q29)))) q40); intro t)
  have h : X.fat Y ((g.trim Z).cut t) ≤ X.fat Y (Z.cut t) := by
    rw [Bins.trim,cut_clamp]
    split_ifs
    · rw [fat_bot]; exact fat_nonneg ..
    · rw [fat_top]; exact fat_nonneg ..
    · exact le_rfl
  unfold fat at h; linarith only [h]

theorem d₁_mid_le : (X.mid Y).d₁ 0 ≤ (X.d₁ 0 + Y.d₁ 0) / 2 := by
  unfold mid; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → |max (1 / 2) 0 * (x + y) - 0| ≤ (|x - 0| + |y - 0|) / 2 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q1 := Stage.Eval.add (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y))
                  have q2 := Stage.Eval.d₁ (Stage.Eval.scale q1 _ (@mid._proof_1 G)) (@Stage.Eval.zero G κ C V X Y (stageOf X Y))
                  have q3 := Stage.Eval.d₁ (@Stage.Eval.x G κ C V X Y (stageOf X Y)) (@Stage.Eval.zero G κ C V X Y (stageOf X Y))
                  have q4 := Stage.Eval.d₁ (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (@Stage.Eval.zero G κ C V X Y (stageOf X Y))
                  have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  have q6 := @Stage.Val.div _ _ _ _ _ _ _ _ 2 _ (Stage.Val.add q3 q4)
                  have q7 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (|max (1 / 2) 0 * (x + y) - 0|) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                    (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (|x - 0| + |y - 0|) (@Scale.R.val G 2))) q0
                  exact Stage.finish _ (Stage.le q2 q6) q7)); intro x y _ _
  simp only [sub_zero, max_eq_left (show (0:ℝˢ) ≤ 1/2 by norm_num)]
  rw [one_div, inv_mul_eq_div, abs_div,abs_of_nonneg (show (0:ℝˢ) ≤ 2 by norm_num)]
  exact div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)

end Flag

namespace Bins
variable (g : Bins G) (X Y Z W : V.Flag)

def bill :=
  X.quadGap Z Y W / 4 + g.err * (X.d₁ 0 + Y.d₁ 0)

theorem sum_fat :
    g.ht * ravg (fun p => Scale.sum (fun i => X.fat Y (g.part p Z i).lo)) ≤ g.bill X Y Z W := by
  have a := (abs_le.mp (g.moments (X.mid Y) Z)).2
  have b := (abs_le.mp (g.moments X Z)).1
  have c := (abs_le.mp (g.moments Y Z)).1
  let Q (T : V.Flag) :=
    g.ht * ravg (fun p => Scale.sum (fun i => T.moment (g.part p Z i).lo))
  apply le_trans (b:=Q (X.mid Y) - (Q X + Q Y)/2)
  · unfold Q; (suffices q0 : ∀ (i : NSA.Obj.El (Shift g)), (ht g * Scale.sum fun i_1 => Flag.fat X Y (part g i Z i_1).lo) ≤ (ht g * Scale.sum fun i_1 => Flag.moment (Flag.mid X Y) (part g i Z i_1).lo) - ((ht g * Scale.sum fun i_1 =>
                 Flag.moment X (part g i Z i_1).lo) + ht g * Scale.sum fun i_1 => Flag.moment Y (part g i Z i_1).lo) / 2 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q3 := Shift g
                  let q5 : (Space.{1}) := internalSpace Dyn
                  let q24 := Space.witness q5
                  have q26 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) q1 :); have q8 := (fun
                    (q7 : NSA.Obj.El q1.obj) => @instSmallRow G g :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q1) q6) q8 (plot_proof q8) :); have q23 := (fun (q10 : Probe) (q11 : NSA.Obj.El
                    (Arr q10.obj q1.obj)) (q12 : NSA.Obj.El q10.obj → NSA.Obj.El (Row g)) (q13 : Plot q12) => have q14 := (Plot.app (@Flag.legal_fat G κ C q10) (@legal_auto _ _ _ (@instAllLegal G κ C) V q10) :);
                    have q15 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q10 :); have q16 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q10 :); have q17 := (Plot.app (@Sector.legal_lo G κ C q10) (@legal_auto _ _ _
                    (@instAllLegal G κ C) V q10) :); have q18 := (Plot.app (@legal_part G κ C g q10) (@legal_auto _ _ _ (@instAllLegal G κ C) V q10) :); have q19 := (Plot.app (@legal_ieval_const q10.obj q1.obj q11 q10) (plot_id q10) :);
                    have q20 := (Plot.app q18 (Plot.app (Plot.asLegal q4 q10) q19) :); have q21 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q10 :); (Plot.app (Plot.app (Plot.app q14 q15) q16) (Plot.app q17 (Plot.app
                    (Plot.app q20 q21) q13)) :) :); have q25 := (@plot_fun q1 (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) q5 q24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                    (fun i i_1 => Flag.fat X Y (part g (q2 i) Z i_1).lo) q23 :); (Plot.app q9 q25 :)
                  have q27 := @instSmallRow G g
                  have q28 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q24 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Flag.fat X Y (part g i Z i_1).lo) q26
                  have q29 := instHFiniteHFin g.k
                  have q30 := @instNonemptyElShift G g
                  let q31 := HDist.measure (HDist.unif q3)
                  have q32 := @HMeasure.slim_of_testable _ q31 (@Scale.Small.testable _ _ (@instSmallShift G g))
                  have q33 := @instModMassMeasure q3 G (HDist.unif q3)
                  have q34 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => Scale.sum fun i_1 => Flag.fat X Y (part g i Z i_1).lo) q28
                  have q56 := fun (q35 : Probe) (q36 : NSA.Obj.El q35.obj → NSA.Obj.El q3) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) q35 :); have q40 := (plot_proof (fun
                    (q39 : NSA.Obj.El q35.obj) => q27) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q35) q38) (fun (q39 : NSA.Obj.El q35.obj) => q27) q40 :); have q54 := (fun (q42 : Probe) (q43 : NSA.Obj.El
                    (Arr q42.obj q35.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El (Row g)) (q45 : Plot q44) => have q46 := (Plot.app (@Flag.legal_moment G κ C q42) (@legal_auto _ _ _ (@instAllLegal G κ C) V q42) :);
                    have q47 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (Flag.mid X Y) q42 :); have q48 := (Plot.app (@Sector.legal_lo G κ C q42) (@legal_auto _ _ _ (@instAllLegal G κ C) V q42) :); have q49 := (Plot.app
                    (@legal_part G κ C g q42) (@legal_auto _ _ _ (@instAllLegal G κ C) V q42) :); have q50 := (Plot.app (@legal_ieval_const q42.obj q35.obj q43 q42) (plot_id q42) :); have q51 := (Plot.app q49 (Plot.app
                    (Plot.asLegal q37 q42) q50) :); have q52 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q42 :); (Plot.app (Plot.app q46 q47) (Plot.app q48 (Plot.app (Plot.app q51 q52) q45)) :) :); have q55 := (@plot_fun q35
                    (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) q5 q24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.moment (Flag.mid X Y) (part g
                    (q36 i) Z i_1).lo) q54 :); (Plot.app q41 q55 :)
                  have q57 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q24 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Flag.moment (Flag.mid X Y)
                    (part g i Z i_1).lo) q56
                  have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => Scale.sum fun i_1 => Flag.moment (Flag.mid X Y) (part g i Z i_1).lo) q57
                  have q80 := fun (q59 : Probe) (q60 : NSA.Obj.El q59.obj → NSA.Obj.El q3) (q61 : Plot q60) => have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) q59 :); have q64 := (plot_proof (fun
                    (q63 : NSA.Obj.El q59.obj) => q27) :); have q65 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q59) q62) (fun (q63 : NSA.Obj.El q59.obj) => q27) q64 :); have q78 := (fun (q66 : Probe) (q67 : NSA.Obj.El
                    (Arr q66.obj q59.obj)) (q68 : NSA.Obj.El q66.obj → NSA.Obj.El (Row g)) (q69 : Plot q68) => have q70 := (Plot.app (@Flag.legal_moment G κ C q66) (@legal_auto _ _ _ (@instAllLegal G κ C) V q66) :);
                    have q71 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q66 :); have q72 := (Plot.app (@Sector.legal_lo G κ C q66) (@legal_auto _ _ _ (@instAllLegal G κ C) V q66) :); have q73 := (Plot.app (@legal_part G κ C g q66)
                    (@legal_auto _ _ _ (@instAllLegal G κ C) V q66) :); have q74 := (Plot.app (@legal_ieval_const q66.obj q59.obj q67 q66) (plot_id q66) :); have q75 := (Plot.app q73 (Plot.app (Plot.asLegal q61 q66) q74) :);
                    have q76 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q66 :); (Plot.app (Plot.app q70 q71) (Plot.app q72 (Plot.app (Plot.app q75 q76) q69)) :) :); have q79 := (@plot_fun q59 (fun i => NSA.Obj.El (Row g))
                    (fun i x => Scale.R G) q5 q24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.moment X (part g (q60 i) Z i_1).lo) q78 :); (Plot.app q65 q79 :)
                  have q81 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q24 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Flag.moment X (part g i Z i_1).lo) q80
                  have q82 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => Scale.sum fun i_1 => Flag.moment X (part g i Z i_1).lo) q81
                  have q104 := fun (q83 : Probe) (q84 : NSA.Obj.El q83.obj → NSA.Obj.El q3) (q85 : Plot q84) => have q86 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) q83 :); have q88 := (plot_proof (fun
                    (q87 : NSA.Obj.El q83.obj) => q27) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q83) q86) (fun (q87 : NSA.Obj.El q83.obj) => q27) q88 :); have q102 := (fun (q90 : Probe) (q91 : NSA.Obj.El
                    (Arr q90.obj q83.obj)) (q92 : NSA.Obj.El q90.obj → NSA.Obj.El (Row g)) (q93 : Plot q92) => have q94 := (Plot.app (@Flag.legal_moment G κ C q90) (@legal_auto _ _ _ (@instAllLegal G κ C) V q90) :);
                    have q95 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q90 :); have q96 := (Plot.app (@Sector.legal_lo G κ C q90) (@legal_auto _ _ _ (@instAllLegal G κ C) V q90) :); have q97 := (Plot.app (@legal_part G κ C g q90)
                    (@legal_auto _ _ _ (@instAllLegal G κ C) V q90) :); have q98 := (Plot.app (@legal_ieval_const q90.obj q83.obj q91 q90) (plot_id q90) :); have q99 := (Plot.app q97 (Plot.app (Plot.asLegal q85 q90) q98) :);
                    have q100 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q90 :); (Plot.app (Plot.app q94 q95) (Plot.app q96 (Plot.app (Plot.app q99 q100) q93)) :) :); have q103 := (@plot_fun q83 (fun i => NSA.Obj.El (Row g))
                    (fun i x => Scale.R G) q5 q24 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.moment Y (part g (q84 i) Z i_1).lo) q102 :); (Plot.app q89 q103 :)
                  have q105 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q24 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Flag.moment Y (part g i Z i_1).lo) q104
                  have q106 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q31) (fun i => Scale.sum fun i_1 => Flag.moment Y (part g i Z i_1).lo) q105
                  have q107 := Sums.add _ (Sums.mul_left _ (ht g) q82) (Sums.mul_left _ (ht g) q106)
                  have q108 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  have q109 := Sums.sub _ (Sums.mul_left _ (ht g) q58) (Sums.div _ 2 q107)
                  have q110 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q32 q33 _ (@instSupportSupp q3 q31)
                  have q111 := @Scale.instIsStrictOrderedRingR G
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.mul_left _ (ht g) q34) q109 True.intro q0)); intro; 
                                (suffices q0 : (by rename_i qi1; exact (∀ (i : NSA.Obj.El (Row g)), ht g * Flag.fat X Y (part g qi1 Z i).lo ≤ ht g * Flag.moment (Flag.mid X Y) (part g qi1 Z i).lo - (ht g * Flag.moment X
                                                     (part g qi1 Z i).lo + ht g * Flag.moment Y (part g qi1 Z i).lo) / 2) : Prop) from (by
                                    rename_i qi1
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q4 := internalSpace Dyn
                                    have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Row g)) (q3 : Plot q2) => have q5 := (Plot.app (@Flag.legal_fat G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :);
                                      have q6 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q1 :); have q7 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q1 :); have q8 := (Plot.app (@Sector.legal_lo G κ C q1)
                                      (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q9 := (Plot.app (@legal_part G κ C g q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                      (Shift g)) qi1 q1 :); have q11 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q1 :); have q12 := (Plot.app q8 (Plot.app (Plot.app (Plot.app q9 q10) q11) q3) :);
                                      (Plot.app (Plot.app (Plot.app q5 q6) q7) q12 :)
                                    let q14 := Space.witness q4
                                    have q15 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.fat X Y
                                      (part g qi1 Z i).lo) q13
                                    have q16 := @instSmallRow G g
                                    have q17 := @Scale.small_hFinite _ _ q16
                                    let q18 := HMeasure.count (HFinset.univ (Row g))
                                    have q19 := @testable_sub _ (HFinset.pred (HFinset.univ (Row g))) (@Scale.Small.testable _ _ q16)
                                    have q20 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q19
                                    have q21 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q16)
                                    have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval q18) (fun i => Flag.fat X Y (part g qi1 Z i).lo) q15
                                    have q33 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El (Row g)) (q25 : Plot q24) => have q26 := (Plot.app (@Flag.legal_moment G κ C q23) (@legal_auto _ _ _ (@instAllLegal G κ C) V q23) :);
                                      have q27 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (Flag.mid X Y) q23 :); have q28 := (Plot.app (@Sector.legal_lo G κ C q23) (@legal_auto _ _ _ (@instAllLegal G κ C) V q23) :);
                                      have q29 := (Plot.app (@legal_part G κ C g q23) (@legal_auto _ _ _ (@instAllLegal G κ C) V q23) :); have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) qi1 q23 :);
                                      have q31 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q23 :); have q32 := (Plot.app q28 (Plot.app (Plot.app (Plot.app q29 q30) q31) q25) :); (Plot.app (Plot.app q26 q27) q32 :)
                                    have q34 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.moment (Flag.mid X Y)
                                      (part g qi1 Z i).lo) q33
                                    have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval q18) (fun i => Flag.moment (Flag.mid X Y) (part g qi1 Z i).lo) q34
                                    have q46 := fun (q36 : Probe) (q37 : NSA.Obj.El q36.obj → NSA.Obj.El (Row g)) (q38 : Plot q37) => have q39 := (Plot.app (@Flag.legal_moment G κ C q36) (@legal_auto _ _ _ (@instAllLegal G κ C) V q36) :);
                                      have q40 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q36 :); have q41 := (Plot.app (@Sector.legal_lo G κ C q36) (@legal_auto _ _ _ (@instAllLegal G κ C) V q36) :); have q42 := (Plot.app
                                      (@legal_part G κ C g q36) (@legal_auto _ _ _ (@instAllLegal G κ C) V q36) :); have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) qi1 q36 :); have q44 := (@legal_auto _ _ _
                                      (@Flag.instAllLegal G κ C V) Z q36 :); have q45 := (Plot.app q41 (Plot.app (Plot.app (Plot.app q42 q43) q44) q38) :); (Plot.app (Plot.app q39 q40) q45 :)
                                    have q47 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.moment X
                                      (part g qi1 Z i).lo) q46
                                    have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval q18) (fun i => Flag.moment X (part g qi1 Z i).lo) q47
                                    have q59 := fun (q49 : Probe) (q50 : NSA.Obj.El q49.obj → NSA.Obj.El (Row g)) (q51 : Plot q50) => have q52 := (Plot.app (@Flag.legal_moment G κ C q49) (@legal_auto _ _ _ (@instAllLegal G κ C) V q49) :);
                                      have q53 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q49 :); have q54 := (Plot.app (@Sector.legal_lo G κ C q49) (@legal_auto _ _ _ (@instAllLegal G κ C) V q49) :); have q55 := (Plot.app
                                      (@legal_part G κ C g q49) (@legal_auto _ _ _ (@instAllLegal G κ C) V q49) :); have q56 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) qi1 q49 :); have q57 := (@legal_auto _ _ _
                                      (@Flag.instAllLegal G κ C V) Z q49 :); have q58 := (Plot.app q54 (Plot.app (Plot.app (Plot.app q55 q56) q57) q51) :); (Plot.app (Plot.app q52 q53) q58 :)
                                    have q60 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.moment Y
                                      (part g qi1 Z i).lo) q59
                                    have q61 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval q18) (fun i => Flag.moment Y (part g qi1 Z i).lo) q60
                                    have q62 := Sums.add _ (Sums.mul_left _ (ht g) q48) (Sums.mul_left _ (ht g) q61)
                                    have q63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q64 := Sums.sub _ (Sums.mul_left _ (ht g) q35) (Sums.div _ 2 q62)
                                    have q65 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportCount (Row g) (HFinset.univ (Row g)))
                                    have q66 := @Scale.instIsStrictOrderedRingR G
                                    exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.mul_left _ (ht g) q22) q64 True.intro q0)); intro; unfold Flag.fat; apply le_of_eq; ring
  rw [Flag.tr_mid] at a
  have h := X.bend_trim Y Z g
  have l := X.bend_le Y Z W
  unfold Flag.bend at h l
  unfold bill Q
  linarith only [a,b,c,h,l,mul_le_mul_of_nonneg_left (X.d₁_mid_le Y) g.err_nn]

private theorem charge_close (U T : V.Flag) (c : ℝˢ) (m : G.Mod c)
    (h : T.Within (c-g.h) (c+g.h)) (r : G.R) :
    U.excess (V.const c m) (r + g.ht) ≤ U.excess T r := by
  unfold Flag.excess ht
  (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → c - g.h ≤ y ∧ y ≤ c + g.h → max (x + -(Scale.R.val r + g.h) - c) 0 ^ 2 + max (c + -(Scale.R.val r + g.h) - x) 0 ^ 2 ≤ max (x + -Scale.R.val r - y) 0 ^ 2 + max
     (y + -Scale.R.val r - x) 0 ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stage.Scalar.add (@Stage.scalar_default G r) (Stage.scalar_rep _ (@mh G g))
      have q2 := Stage.Eval.tail (@Stage.Eval.x G κ C V U T (stageOf U T)) (@Stage.Eval.const _ κ C V U T (stageOf U T) _ m) (Stage.Scalar.neg q1)
      have q3 := Stage.Eval.tail (@Stage.Eval.const _ κ C V U T (stageOf U T) _ m) (@Stage.Eval.x G κ C V U T (stageOf U T)) (Stage.Scalar.neg q1)
      have q4 := Stage.le (Stage.Val.add q2 q3) (@Stage.Val.add G κ C V U T _ _ _ _ _ (@Stage.Eval.tail G κ C V U T _ U T _ _ (@Stage.Eval.x G κ C V U T (stageOf U T)) (@Stage.Eval.y G κ C V U T _) _ _ (@Stage.Scalar.neg G r _
        (@Stage.scalar_default G r))) (@Stage.Eval.tail G κ C V U T _ T U _ _ (@Stage.Eval.y G κ C V U T _) (@Stage.Eval.x G κ C V U T (stageOf U T)) _ _ (@Stage.Scalar.neg G r _ (@Stage.scalar_default G r))))
      have q5 := Stage.usingHyp _ q4 (@Stage.Two.hyp G κ C V U T _ _ _ (@Stage.Eval.within_iff G κ C V U T _ T _ (@Stage.Eval.y G κ C V U T _) _ _)) h
      exact Stage.finish _ q5 q0))
  intro x y _ _ hy
  apply add_le_add
  all_goals apply pow_le_pow_left₀ (le_max_right ..) (max_le_max (by linarith only [hy.1,hy.2]) le_rfl)

/-- Recentered excess sum bound. -/
theorem excess_center (p) (r : G.R) :
    Scale.sum (fun i => (g.part p Z i).charge X _ (g.center_mod (hval i)) (r + g.ht)) ≤
      X.excess (g.trim Z) r := by
  apply le_trans _ ((g.slices p Z).excess X (g.trim Z) r)
  (suffices q0 : ∀ (i : NSA.Obj.El (Row g)), Sector.charge (part g p Z i) X (center g (hval i)) (center_mod g (hval i)) (r + ht g) ≤ Flag.excess (Sector.see (Slices.slice (slices g p Z) i) X) (Sector.see (Slices.slice (slices g p Z) i)
     (trim g Z)) r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := g.n + 1
      have q13 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      have q21 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Row g)) (q3 : Plot q2) => have q4 := (Plot.app (@Sector.legal_charge G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q5 := (Plot.app
        (@legal_part G κ C g q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Shift g)) p q1 :); have q7 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q1 :);
        have q8 := (Plot.app q4 (Plot.app (Plot.app (Plot.app q5 q6) q7) q3) :); have q9 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q1 :); have q12 := (fun (q10 : NSA.Obj.El q1.obj) => @hval._proof_1 q11 (q2 q10) :);
        have q14 := (@legal_auto _ _ _ q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) q1 :); have q15 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q14 q3 :); have q16 := (@Plot.app _ _ _ _ _ _ _ _
        (@legal_center G g q1) (fun i => hval (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q15) :); have q18 := (fun (q17 : NSA.Obj.El q1.obj) => @center_mod G g (hval (q2 q17)) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (Plot.app q8 q9) q16) q18 (plot_proof q18) :); have q20 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (r + ht g) q1 :); (Plot.app q19 q20 :)
      have q22 := @center_mod G g
      have q23 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sector.charge
        (part g p Z i) X (center g (hval i)) (q22 (hval i)) (r + ht g)) q21
      have q24 := @instSmallRow G g
      have q25 := @Scale.small_hFinite _ _ q24
      have q26 := @testable_sub _ (HFinset.pred (HFinset.univ (Row g))) (@Scale.Small.testable _ _ q24)
      have q27 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q26
      have q28 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q24)
      have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Row g)))) (fun i => Sector.charge (part g p Z i) X (center g (hval i)) (q22 (hval i))
        (r + ht g)) q23
      have q44 := fun (q30 : Probe) (q31 : NSA.Obj.El q30.obj → NSA.Obj.El (Row g)) (q32 : Plot q31) => have q33 := (Plot.app (@Sector.legal_obj G κ C q30) (@legal_auto _ _ _ (@instAllLegal G κ C) V q30) :); have q34 := (Plot.app
        (@Slices.legal_slice G κ C q30) (@legal_auto _ _ _ (@instAllLegal G κ C) V q30) :); have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q11 q30 :); have q36 := (@legal_auto _ _ _ (@Slices.instAllLegal G κ C V q11)
        (slices g p Z) q30 :); have q37 := (Plot.app q33 (Plot.app (Plot.app (Plot.app q34 q35) q36) q32) :); have q38 := (Plot.app (@Sector.legal_see G κ C q30) (@legal_auto _ _ _ (@instAllLegal G κ C) V q30) :); have q39 := (Plot.app q38
        (Plot.app (Plot.app (Plot.app q34 q35) q36) q32) :); have q40 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q30 :); have q41 := (Plot.app (Plot.app (@Flag.legal_excess G κ C q30) q37) (Plot.app q39 q40) :);
        have q42 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) (trim g Z) q30 :); (Plot.app (Plot.app q41 (Plot.app q39 q42)) (@legal_auto _ _ _ (Scale.instAllLegalR G) r q30) :)
      have q45 := @legal_fun (NSA.Obj.El (Row g)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Row g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.excess
        (Sector.see (Slices.slice (slices g p Z) i) X) (Sector.see (Slices.slice (slices g p Z) i) (trim g Z)) r) q44
      have q46 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Row g)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Row g)))) (fun i => Flag.excess (Sector.see (Slices.slice (slices g p Z) i) X) (Sector.see
        (Slices.slice (slices g p Z) i) (trim g Z)) r) q45
      have q47 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportCount (Row g) (HFinset.univ (Row g)))
      have q48 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q29 q46 True.intro q0)); intro i
  apply g.charge_close
  rw [trim,Sector.see, CutMap.map_clamp]
  exact g.within p Z i

/-- Expected distance loss. -/
def loss := ravg (fun p => (g.slices p Z).loss X Y)
theorem legal_loss :
    Legal (fun V : C.Obj => g.loss (V:=V)) := by unfold loss; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                   (legal_ravg J_3) (legal_auto (Shift g) J_3)) (plot_proof fun i => Scale.Small.testable G (Shift g))) (plot_proof fun i => (fun {G} g => instHFiniteHFin g.k) g)) (plot_proof fun i =>
                                                   instNonemptyElShift g)) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Slices.legal_loss J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
      (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (legal_auto (g.n + 1) J_4)) (plot_proof fun i => instSmallRow g))
      (Plot.app (Plot.app (Plot.app (legal_slices g J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
      (legal_ieval_const r_3 J_4) (plot_id J_4))))))) ‹Plot x_4›) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4)
      (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))

theorem loss_nonneg : 0 ≤ g.loss X Y Z := by
  unfold loss; (suffices q0 : ∀ (i : NSA.Obj.El (Shift g)), 0 ≤ Slices.loss (slices g i Z) X Y from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q1 := instHFiniteHFin g.k
                   have q2 := @instNonemptyElShift G g
                   let q3 := HDist.measure (HDist.unif (Shift g))
                   have q4 := @HMeasure.slim_of_testable _ q3 (@Scale.Small.testable _ _ (@instSmallShift G g))
                   have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) 0 rfl
                   have q19 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El (Shift g)) (q8 : Plot q7) => have q9 := (Plot.app (@Slices.legal_loss G κ C q6) (@legal_auto _ _ _ (@instAllLegal G κ C) V q6) :);
                     have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (g.n + 1) q6 :); have q12 := (fun (q11 : NSA.Obj.El q6.obj) => @instSmallRow G g :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q9 q10) q12
                     (@plot_proof q6 _ q12) :); have q14 := (Plot.app (@legal_slices G κ C g q6) (@legal_auto _ _ _ (@instAllLegal G κ C) V q6) :); have q15 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q6 :);
                     have q16 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q6 :); have q17 := (Plot.app (Plot.app q13 (Plot.app (Plot.app q14 q8) q15)) q16 :); have q18 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q6 :);
                     (Plot.app q17 q18 :)
                   have q20 := @instSmallRow G g
                   have q21 := @legal_fun (NSA.Obj.El (Shift g)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Shift g)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                     Slices.loss (slices g i Z) X Y) q19
                   have q22 := @instModMassMeasure (Shift g) G (HDist.unif (Shift g))
                   have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Shift g)) ravg (instSummatorRElReval q3) (fun i => Slices.loss (slices g i Z) X Y) q21
                   have q24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q4 q22 _ (@instSupportSupp (Shift g) q3)
                   have q25 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q5 q23 True.intro q0)); intro; exact Slices.loss_nonneg ..

private theorem amortize (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) (x y : G.R)
    (h : ∀ p, (g.slices p Z).loss X Y ≤ 16 * r *
      Scale.sum (fun i => X.fat Y (g.part p Z i).lo) + 2*x + 2*y) :
    g.loss X Y Z ≤ 16*r*(g.bill X Y Z W / g.ht) + 2*x + 2*y := by
  apply le_trans _ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hh).mpr (g.sum_fat X Y Z W)) (by positivity)) le_rfl) le_rfl)
  unfold loss; (suffices q0 : ∀ (i : NSA.Obj.El (Shift g)), Slices.loss (slices g i Z) X Y ≤ (16 * r * Scale.sum fun i_1 => Flag.fat X Y (part g i Z i_1).lo) + 2 * x + 2 * y from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q3 := Shift g
                   have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Slices.legal_loss G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (fixed ℕ)) (g.n + 1) q1 :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @instSmallRow G g :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q5 q6) q8 (@plot_proof q1 _ q8) :); have q10 := (Plot.app
                     (@legal_slices G κ C g q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q11 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q1 :); have q12 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q1 :);
                     have q13 := (Plot.app (Plot.app q9 (Plot.app (Plot.app q10 q4) q11)) q12 :); have q14 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q1 :); (Plot.app q13 q14 :)
                   let q16 : (Space.{1}) := Space.witness (internalSpace Dyn)
                   have q17 := @instSmallRow G g
                   have q18 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Slices.loss (slices g i Z) X Y) q15
                   have q19 := instHFiniteHFin g.k
                   have q20 := @instNonemptyElShift G g
                   let q21 := HDist.measure (HDist.unif q3)
                   have q22 := @HMeasure.slim_of_testable _ q21 (@Scale.Small.testable _ _ (@instSmallShift G g))
                   have q23 := @instModMassMeasure q3 G (HDist.unif q3)
                   have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q21) (fun i => Slices.loss (slices g i Z) X Y) q18
                   have q46 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El q3) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Row g) q25 :);
                     have q30 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q25) q28) (fun (q29 : NSA.Obj.El q25.obj) => q17) (@plot_proof q25 _ (fun (q29 : NSA.Obj.El q25.obj) => q17)) :); have q44 := (fun (q31 : Probe)
                     (q32 : NSA.Obj.El (Arr q31.obj q25.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El (Row g)) (q34 : Plot q33) => have q35 := (Plot.app (@Flag.legal_fat G κ C q31) (@legal_auto _ _ _ (@instAllLegal G κ C) V q31) :);
                     have q36 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q31 :); have q37 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q31 :); have q38 := (Plot.app (@Sector.legal_lo G κ C q31) (@legal_auto _ _ _
                     (@instAllLegal G κ C) V q31) :); have q39 := (Plot.app (@legal_part G κ C g q31) (@legal_auto _ _ _ (@instAllLegal G κ C) V q31) :); have q40 := (Plot.app (@legal_ieval_const q31.obj q25.obj q32 q31) (plot_id q31) :);
                     have q41 := (Plot.app q39 (Plot.app (Plot.asLegal q27 q31) q40) :); have q42 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q31 :); (Plot.app (Plot.app (Plot.app q35 q36) q37) (Plot.app q38 (Plot.app
                     (Plot.app q41 q42) q34)) :) :); have q45 := (@plot_fun q25 (fun i => NSA.Obj.El (Row g)) (fun i x => Scale.R G) (internalSpace Dyn) q16 (fun i => instLawElInternalSpaceDyn (Row g)) (fun i x =>
                     Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.fat X Y (part g (q26 i) Z i_1).lo) q44 :); (Plot.app q30 q45 :)
                   have q47 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun i_1 => Flag.fat X Y
                     (part g i Z i_1).lo) q46
                   have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q21) (fun i => Scale.sum fun i_1 => Flag.fat X Y (part g i Z i_1).lo) q47
                   have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                   have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   have q51 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q22) (2 * x) rfl
                   have q52 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q22) (2 * y) rfl
                   have q53 := Sums.add _ (Sums.add _ (Sums.mul_left _ (16 * r) q48) q51) q52
                   have q54 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ (@instSupportSupp q3 q21)
                   have q55 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q24 q53 True.intro q0)); exact h

theorem loss_zero_bound (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) :
    g.loss X Y Z ≤
      16 * r * (g.bill X Y Z W / g.ht) +
      2 * X.excess 0 r + 2 * Y.excess 0 r :=
  g.amortize _ _ _ _ hh hr _ _ (fun _ => Slices.loss_bound_zero _ _ _ hr)

theorem loss_center_bound (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) :
    g.loss X Y Z ≤
      16 * (r + g.ht) * (g.bill X Y Z W / g.ht) +
      2 * X.excess (g.trim Z) r + 2 * Y.excess (g.trim Z) r := by
  apply g.amortize _ _ _ _ hh (by positivity)
  intro p
  apply ((g.slices p Z).loss_bound (lc := by exact fun I => legal_center g I) X Y _ g.center_mod g.center_step
    (add_nonneg hr hh.le)).trans
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (g.excess_center X Z ..) (by norm_num)))
    (mul_le_mul_of_nonneg_left (g.excess_center Y Z ..) (by norm_num))

theorem loss_edge (T : V.Flag) :
    g.loss X Y T ≤ X.quadGap Y Z W + g.loss X Z T + g.loss Y W T := by
  unfold loss; (suffices q0 : ∀ (i : NSA.Obj.El (Shift g)), Slices.loss (slices g i T) X Y ≤ Flag.quadGap X Y Z W + Slices.loss (slices g i T) X Z + Slices.loss (slices g i T) Y W from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q3 := Shift g
                   have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Slices.legal_loss G κ C q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (fixed ℕ)) (g.n + 1) q1 :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @instSmallRow G g :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q5 q6) q8 (@plot_proof q1 _ q8) :); have q10 := (Plot.app
                     (@legal_slices G κ C g q1) (@legal_auto _ _ _ (@instAllLegal G κ C) V q1) :); have q11 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) T q1 :); have q12 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q1 :);
                     have q13 := (Plot.app (Plot.app q9 (Plot.app (Plot.app q10 q4) q11)) q12 :); have q14 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q1 :); (Plot.app q13 q14 :)
                   let q16 : (Space.{1}) := Space.witness (internalSpace Dyn)
                   have q17 := @instSmallRow G g
                   have q18 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Slices.loss (slices g i T) X Y) q15
                   have q19 := instHFiniteHFin g.k
                   have q20 := @instNonemptyElShift G g
                   let q21 := HDist.measure (HDist.unif q3)
                   have q22 := @HMeasure.slim_of_testable _ q21 (@Scale.Small.testable _ _ (@instSmallShift G g))
                   have q23 := @instModMassMeasure q3 G (HDist.unif q3)
                   have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q21) (fun i => Slices.loss (slices g i T) X Y) q18
                   have q25 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q22) (Flag.quadGap X Y Z W) rfl
                   have q38 := fun (q26 : Probe) (q27 : NSA.Obj.El q26.obj → NSA.Obj.El q3) (q28 : Plot q27) => have q29 := (Plot.app (@Slices.legal_loss G κ C q26) (@legal_auto _ _ _ (@instAllLegal G κ C) V q26) :);
                     have q30 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (g.n + 1) q26 :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q29 q30) (fun (q31 : NSA.Obj.El q26.obj) => q17) (@plot_proof q26 _ (fun
                     (q31 : NSA.Obj.El q26.obj) => q17)) :); have q33 := (Plot.app (@legal_slices G κ C g q26) (@legal_auto _ _ _ (@instAllLegal G κ C) V q26) :); have q34 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) T q26 :);
                     have q35 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) X q26 :); have q36 := (Plot.app (Plot.app q32 (Plot.app (Plot.app q33 q28) q34)) q35 :); have q37 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Z q26 :);
                     (Plot.app q36 q37 :)
                   have q39 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Slices.loss (slices g i T) X Z) q38
                   have q40 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q21) (fun i => Slices.loss (slices g i T) X Z) q39
                   have q53 := fun (q41 : Probe) (q42 : NSA.Obj.El q41.obj → NSA.Obj.El q3) (q43 : Plot q42) => have q44 := (Plot.app (@Slices.legal_loss G κ C q41) (@legal_auto _ _ _ (@instAllLegal G κ C) V q41) :);
                     have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (g.n + 1) q41 :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q44 q45) (fun (q46 : NSA.Obj.El q41.obj) => q17) (@plot_proof q41 _ (fun
                     (q46 : NSA.Obj.El q41.obj) => q17)) :); have q48 := (Plot.app (@legal_slices G κ C g q41) (@legal_auto _ _ _ (@instAllLegal G κ C) V q41) :); have q49 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) T q41 :);
                     have q50 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) Y q41 :); have q51 := (Plot.app (Plot.app q47 (Plot.app (Plot.app q48 q43) q49)) q50 :); have q52 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) W q41 :);
                     (Plot.app q51 q52 :)
                   have q54 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q16 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Slices.loss (slices g i T) Y W) q53
                   have q55 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q21) (fun i => Slices.loss (slices g i T) Y W) q54
                   have q56 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ (@instSupportSupp q3 q21)
                   have q57 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q24 (Sums.add _ (Sums.add _ q25 q40) q55) True.intro q0)); intro; exact Slices.loss_edge ..

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
