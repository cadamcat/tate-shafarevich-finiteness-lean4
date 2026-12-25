-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Basket
public import OAI.NumberTheory.EllipticRank.Geo.Cars
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

abbrev Masks (p : (fixed Stage)) : Type := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
abbrev Baskets (p : (fixed Stage)) : Type := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)

private theorem large_int (x : G.R) : ∃ n : ℕˢ, G.Mod n ∧ x ≤ G.res n := by
  obtain ⟨n,ha,hb⟩ : ∃ n : ℕˢ, x.val ≤ n ∧ (n : ℝˢ) ≤ |x.val| + 1 := by
    (suffices q0 : ∀ (capture : ℝ), @Exists ℕ (fun (n : ℕ) => @And (capture ≤ Nat.cast n) (@LE.le ℝ _ (Nat.cast n) (@HAdd.hAdd ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ capture) 1))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q14 := @instAddHy._proof_1 ℝ Real.instAdd (|Scale.R.val x|) 1
        have q15 := @internal_abs ℝ Real.linearOrder Real.instAddGroup (Scale.R.val x)
        have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q16 (Scale.R.val x) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Scale.R.val x) _ q17
          (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q19 (@Transfer.tr_std q16 Type ℝ) :); (Transfer.doneBase q16 _ q20 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℝ) q21 :)
        have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Scale.R.val x) q2) => have q29 := (fun (q4 : NSA.Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ)
          (q7 : Rep q5.stage q4 q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Scale.R.val x) _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q6 (@Transfer.Prog.models_empty q5.stage) q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q6 i)) q8 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q6 i)) (@Transfer.Prog.models_empty q5.stage) q10 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q23) _ q8 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|Scale.R.val x|) _ (fun i => |q2 (q5.run i)|) (@Transfer.Prog.models_empty q5.stage)
          (Transfer.rep_rewrite _ _ _ q15 _ _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q5.stage ℝ 1) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (|Scale.R.val x| + 1) _ (fun i => |q2 (q5.run i)| + 1) q13 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q26) :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :);
          (Transfer.tr_and _ _ _ _ q12 q28 :) :); have q30 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun n => Scale.R.val x ≤ hnatCast n ∧ hnatCast n ≤ |Scale.R.val x| + 1) (fun i n => q2 i ≤ Nat.cast n ∧ Nat.cast n ≤ |q2 i| + 1)
          (@Transfer.tr_std q1 Type ℕ) q29 :); have q32 := (Transfer.finish _ _ q30 (fun (q31 : ShelfModel.Sample) => q0 (q2 q31)) :); (Transfer.doneBase q1 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q33 :)
        exact Transfer.doneClose _ _ q35); intro capture)
    exact ⟨_,(le_abs_self _).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (abs_nonneg _)).le⟩
  have hn : G.Mod n := by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast n
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                           let q10 := Tropic.Op.neg q5 (Scale.R.val x)
                           let q11 := Tropic.Step.zero q5
                           let q12 := Tropic.Op.sub q5 q2 (|Scale.R.val x| + 1)
                           let q13 := Tropic.Op.sub q5 |Scale.R.val x| (Scale.R.val x)
                           let q14 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => Scale.R.val x) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                                              Tropic.Op.sub q5 |Scale.R.val x| q10) fun h => |Scale.R.val x|))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q6) fun h => |Scale.R.val x| + 1) (Tropic.fork q5 7 (fun h => q12)
                             (Tropic.fork q5 8 (fun h => q2) fun h => q13))) }
                           have q15 := Tropic.spot_intro q5 q14 1 (Scale.R.val x) 19 rfl rfl
                           have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 19 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q5 q14 2 q11 19 rfl rfl) (Tropic.Op.negRow q5 (Scale.R.val x))
                           have q17 := Tropic.spot_intro q5 q14 4 (|Scale.R.val x|) 19 rfl rfl
                           have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q14 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q10 19 rfl rfl) _ _ q17 (Tropic.Op.subRow q5 (|Scale.R.val x|) q10)
                           have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q18
                           have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ q17 q6 _ (@Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 6 _ 19 rfl rfl) rfl) _
                             (@Tropic.Lin.radd q5 q14 q12 _ (@Tropic.spot_intro q5 q14 7 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 6 _ 19 rfl rfl) q2 _ (@Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                           have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                           have q22 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q14 2 q11 19 rfl rfl) q21
                           let q24 := Tropic.Step.two q5
                           have q31 := Tropic.Op.subRow q5 (|Scale.R.val x|) (Scale.R.val x)
                           have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 9 q13 19 rfl rfl) _ _ q15 _ _ q17 q31
                           have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ q17 q6 _ (Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 6 _ 19 rfl rfl) rfl) _
                             (@Tropic.Lin.radd q5 q14 q12 _ (@Tropic.spot_intro q5 q14 7 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 6 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                           have q42 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 (|Scale.R.val x| + 1)) hb
                           have q43 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q14 7 q12 19 rfl rfl) q42
                           have q62 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) 19 rfl rfl
                           have q64 := fun (q1 : ¬Scale.Mod G q2) => have q26 := (fun (q23 : Tropic.Cmp q5 q24 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q14 _ _ q6 _ (Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) q2 _
                             (@Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q14 _ q24 q2 _ (@Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) q23
                             (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q14 _ 19 rfl rfl)) :); have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) q26 :);
                             have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ true q2 _ q20) _ q28 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q27 :); have q40 := (fun
                             (q35 : Tropic.Promo q5 true q2 (Scale.R.val x)) => have q36 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
                             have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) (@Scale.R.mod G x) q36 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q38 := (Tropic.Mag.weak _ _ _ q24 _ _
                             (Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) _ _ q15 (Tropic.Step.promo_cmp _ _ _ _ q35) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                             have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q37 _ q38)
                             (@Tropic.checked q5 q14 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :); have q48 := (fun (q46 : Tropic.Good q5 true true q2) => have q47 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast n) q46 :);
                             (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q47 :) :); have q50 := (fun (q30 : ¬Tropic.Cmp q5 q24 q2 q13) => have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 9 q13 19 rfl rfl) q30 :);
                             have q44 := (Tropic.Lin.plus q5 q14 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q40) _ q44 :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 19 8))
                             (Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q45) 0 (@Tropic.checked q5 q14 _ 19 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q50) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q52 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 |Scale.R.val x| q10) true (Tropic.Op.maxComp q5 (Scale.R.val x) q10 q51) :);
                             have q53 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q5 q14 3 _ 19 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q53 (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 19 7))) q43 :); have q57 := (fun (q9 : ¬Tropic.Promo q5 false q2 (Scale.R.val x)) => have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1))
                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q9) _ q54 :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 19 8)) (@Tropic.spot_intro q5 _ 8 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q55) 0 (@Tropic.checked q5 q14 _ 19 rfl rfl) q48 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :);
                             have q59 := (Tropic.Step.cmp_link _ q24 _ _ q58 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) (@Scale.R.mod G x) q59
                             (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q61 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) _ _ q15 q58 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5
                             (Scale.v G)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 5 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q2 19 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :);
                             (Tropic.Mag.finish _ _ q63 :)
                           exact Classical.byContradiction q64)
  exact ⟨n,hn,by rw [← Scale.res_val x,Scale.res_le_iff x.mod hn]; (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                    let q4 := Scale.R.val x - hnatCast n
                                                                    let q5 := max q4 0
                                                                    let q6 := Tropic.Op.sub q3 q5 q4
                                                                    let q7 := Tropic.Step.zero q3
                                                                    let q8 := Tropic.Op.sub q3 q5 q7
                                                                    let q9 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h =>
                                                                      q8) fun h => q7)) }
                                                                    have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q5 11 rfl rfl)
                                                                      (Tropic.Op.subRow q3 q5 q4)
                                                                    have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 4 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q5 11 rfl rfl)
                                                                      (Tropic.Op.subRow q3 q5 q7)
                                                                    have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                                    have q13 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                                                    have q14 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q9 4 q7 11 rfl rfl) q13
                                                                    have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q12) (Tropic.Pack.spot (Nat.pow 11 4)) q14
                                                                    have q16 := @Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (Scale.R.val x) (hnatCast n)) ha
                                                                    have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q9 1 q4 11 rfl rfl) q16
                                                                    have q19 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q9 4 q7 11 rfl rfl) rfl
                                                                    let q24 := Tropic.Step.one q3
                                                                    have q28 := fun (q26 : Tropic.Good q3 false false q24) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                                                    have q43 := fun (q1 : ¬AlmostLE (Scale.v G) (Scale.R.val x) (hnatCast n)) => have q25 := (fun (q23 : ¬Tropic.Cmp q3 (Scale.v G) q24 q5) => q1 (@Iff.mpr _ _
                                                                      (@Iff.refl _) q23) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 :); have q31 := (fun (q18 : ¬Tropic.Good q3 false false q6) =>
                                                                      have q20 := (Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q9 3 q8 11 rfl rfl) (Tropic.Op.maxComp q3 q4 q7 q18) :); have q21 := (Tropic.Lin.plus _ _ _ _
                                                                      (Tropic.Pack.spot (Nat.pow 11 4)) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q9 _ q5 _
                                                                      (Tropic.Lin.rzNeg _ _ _ q11)) _ q21 :); (Tropic.Lin.finish q3 q9 false q5 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q9 2 q5 11 rfl rfl)
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q22 0
                                                                      (@Tropic.checked q3 q9 _ 11 rfl rfl) q29 :) :); have q32 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q31) :);
                                                                      have q33 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q9 0 q6 11 rfl rfl) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 11 1))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q33 :); have q41 := (fun (q35 : Tropic.Good q3 true true q8) =>
                                                                      have q36 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q3 q4 q7) q35 :); have q37 := (Tropic.Lin.ofGood _ _ false q5 false _ _
                                                                      (Tropic.spot_intro q3 q9 3 q8 11 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q37 :);
                                                                      have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q9 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q38 :); (Tropic.Lin.finish q3 q9 false q5 false (Tropic.Pack.spot
                                                                      (Nat.pow 11 2)) (Tropic.spot_intro q3 q9 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                      (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                                                      (Nat.pow 11 3)))) q39 0 (@Tropic.checked q3 q9 _ 11 rfl rfl) q29 :) :);
                                                                      (Tropic.Lin.finish q3 q9 true q8 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q34) 0 (@Tropic.checked q3 q9 _ 11 rfl rfl) q41 :)
                                                                    exact Classical.byContradiction q43)⟩

/-- Bounded legal arithmetic progression has zero common difference. -/
private theorem bounded_arith (f : ℕˢ → G.R) (hf : Legal f) (bd : ∀ i, |f i| ≤ 1)
    (c : G.R) (step : ∀ i, f (i+1) - f i = c) : c = 0 := by
  by_contra ne
  obtain ⟨n,hn,ge⟩ := large_int (3/|c|)
  have := Scale.small_hFin hn
  have e := hf.sum_step n
  simp_rw [step] at e
  rw [Scale.sum_const, hcard_hFin] at e
  have : 3 ≤ |f n - f 0| := by
    rw [←e,abs_mul]
    exact (div_le_iff₀ (abs_pos.mpr ne)).mp (ge.trans (le_abs_self _))
  linarith [abs_sub (f n) (f 0), bd 0, bd n]

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

/-- Seat subobject for a node mask. -/
def seats (M : Masks p) := a.view (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask (delta% ρ.2)) (fun ρ => Slot (delta% (delta% ρ.1).2) → Prop) (fun ρ => Seat (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Mask (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) M) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i)))
                                         (q6 : Rep q4.stage M q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                         (fixed Stage) Transfer.Prog.empty p)) _ M _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop)
                                         (fun ρ => Seat ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
                                         (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                         have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                       exact Transfer.doneClose _ _ q16)))

theorem legal_seats : Legal a.seats := by unfold seats; exact fun I => plot_fun fun J r x a_1 => Plot.app (legal_view a J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Mask ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))

private def hubDim (s : Baskets p) := (a.view (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => Scope (delta% (delta% ρ.1).2)) (fun ρ => Basket.roof (delta% ρ.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Basket
                                                     (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                     (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2)
                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :);
                                                     have q10 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _
                                                     (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q12 :);
                                                     (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                                   exact Transfer.doneClose _ _ q16)))).dim

private theorem walk_le {P Q : Window p}
    (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Scope (delta% (delta% ρ.1).2)) (fun ρ => ∀ (z x : Slot
      (delta% (delta% (delta% ρ.1).1).2)), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → (delta% (delta% ρ.1).2) x → (delta% ρ.2) z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Scope
      (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) Q))) :
    (a.view P).dim ≤ (a.view Q).dim := by
  have ready : (a.play (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Stock.Table (Stage.stock (delta% ρ.2))) (fun ρ => Stage.walk (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock.Table
                              (Stage.stock ρ.2)) (fun ρ => Stage.walk ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q7 :)
                            exact Transfer.doneClose _ _ q9)))).ker = ⊥ := a.ready _ (by (suffices q0 : ∀ {p : Stage}, Ready (Stage.e p) (Stage.stock p) p.L⁻¹ (Stage.walk p) from (by
                                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                                             let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                                                             let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q9
                                                                                             have q15 := fun (q5 : ShelfModel.Stage) => have q13 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) =>
                                                                                               have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :);
                                                                                               have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q8 :); have q12 := (@Transfer.Prog.fits q5 ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                                                               Stock.Table (Stage.stock ρ.2)) (fun ρ => Stage.walk ρ.2) q9 q10 (fun i => ⟨PUnit.unit, q6 i⟩) q8 q11 :); (Transfer.doneBase q5 _ q12 :) :);
                                                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q13 :)
                                                                                             have q17 := Transfer.doneClose _ _ q15
                                                                                             have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) =>
                                                                                               have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                               have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q4 :); have q18 := (@Transfer.Prog.models_push q1
                                                                                               ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q10 q9 (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Stock.Table (Stage.stock ρ.2))
                                                                                               (fun ρ => Stage.walk ρ.2) q9 q10 q17) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Stage.walk (q2 i)) q4 q16 :);
                                                                                               have q19 := (@Transfer.Prog.tr_readProp q1 ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Ready (Stage.e ρ.1.2)
                                                                                               (Stage.stock ρ.1.2) ρ.1.2.L⁻¹ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q10 q9 (Transfer.Prog.read
                                                                                               ((_ : PUnit.{1}) × Stage) (fun ρ => Stock.Table (Stage.stock ρ.2)) (fun ρ => Stage.walk ρ.2) q9 q10 q17)) (fun i =>
                                                                                               ⟨⟨PUnit.unit, q2 i⟩, Stage.walk (q2 i)⟩) q18 :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => @q0 (q2 q20)) :);
                                                                                               (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                                                                                             exact Transfer.doneClose _ _ q24); clear p a walk_le P Q h; intro p); exact p.walk_ready)
  rw [← Hom.dim_inf_ker_add_image (a.play (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Stock.Table (Stage.stock (delta% ρ.2))) (fun ρ => Stage.walk (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                 Stock.Table (Stage.stock ρ.2)) (fun ρ => Stage.walk ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
                                                 (fun ρ => Gates ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q7 :)
                                               exact Transfer.doneClose _ _ q9)))),ready,inf_bot_eq,Sub.dim_bot,zero_add]
  apply Sub.dim_mono
  apply a.play_sends
  (suffices q0 : ∀ {p : Stage} {P Q : Scope p}, (∀ (z x : Slot p), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → P x → Q z) → Gate (Stage.stock p) (Stage.walk p) ∧ ∀ (j i : (Stage.stock p).slot)
     (y : (Stage.stock p).Y), Stage.walk p j i y ≠ 0 → P i → Q j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stage
      let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
      let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
      let q27 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8
      have q31 := fun (q22 : ShelfModel.Stage) => have q29 := (fun (q23 : ShelfModel.Sample → Stage) (q24 : Rep q22 p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q23 (@Transfer.Prog.models_empty q22) q24 :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q25 :); have q28 := (@Transfer.Prog.fits q22 ((_ : PUnit.{1}) × Stage) (fun ρ => Stock.Table (Stage.stock ρ.2)) (fun ρ => Stage.walk ρ.2) q8 q27 (fun i =>
        ⟨PUnit.unit, q23 i⟩) q25 q26 :); (Transfer.doneBase q22 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Stage) q29 :)
      have q33 := Transfer.doneClose _ _ q31
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q42 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Scope (q2 (q5.run i))) (q7 : Rep q5.stage P q6) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q10 :);
        have q41 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Scope (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage Q q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run
        (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q9 _ P _ (fun i => q6 (q12.run i)) q15 (Rep.reidx q7 q12) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q9 _ Q _ q13 q16 q14 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (z x : Slot ρ.1.1.2), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → ρ.1.2 x → ρ.2 z) _ _ q17 :); have q40 := (fun (q19 : Reidx q12.stage) (q20 : ∀ (i : ShelfModel.Sample) (z x : Slot (q2 (q5.run (q12.run
        (q19.run i))))), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → q6 (q12.run (q19.run i)) x → q13 (q19.run i) z) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run
        (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q19) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q21 :);
        have q34 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q27 q8 (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Stock.Table (Stage.stock ρ.2)) (fun ρ => Stage.walk ρ.2) q8 q27 q33)
        (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q19.run i)))⟩) (fun i => Stage.walk (q2 (q5.run (q12.run (q19.run i))))) q21 q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q9 _ P _ (fun i => q6 (q12.run
        (q19.run i))) q34 (Rep.reidx (Rep.reidx q7 q12) q19) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q9 _ Q _ (fun i => q13 (q19.run i)) q35 (Rep.reidx q14 q19) :); have q37 := (Transfer.Prog.tr_readProp _
        (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i : (Stage.stock ρ.1.1.1.2).slot) (y : (Stage.stock ρ.1.1.1.2).Y), ρ.1.1.2 j i y ≠ 0 → ρ.1.2 i → ρ.2 j) _ _ q36 :); have q39 := (Transfer.finish _ _ q37 (fun
        (q38 : ShelfModel.Sample) => q0 (q20 q38)) :); (Transfer.doneBase q19.stage _ q39 :) :); (Transfer.dischargeProof _ _ _ h _ q18 q40 :) :); (Transfer.discharge _ _ _ _ _ q11 q41 :) :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q43 :); (Transfer.discharge _ _ _ _ _ q44 q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q45 :)
      exact Transfer.doneClose _ _ q47); clear p a walk_le P Q h ready; intro p P Q h)
  exact ⟨p.walk_ready.gate, fun _ _ _ e => h _ _ (Stage.walk_edge e).1 (Stage.walk_edge e).2⟩

set_option maxHeartbeats 4000000 in
/-- Walk lets us compare seat and corresponding hub mask in both directions. -/
private theorem loaded (M : Masks p) :
    (a.seats M).dim = a.hubDim (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (fun ρ => Basket.load (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
      Mask (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p) M) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i)))
                                      (q6 : Rep q4.stage M q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                      have q8 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                      (fixed Stage) Transfer.Prog.empty p)) _ M _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Basket ρ.1.2) (fun ρ =>
                                      Basket.load ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
                                      (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                      have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                    exact Transfer.doneClose _ _ q16))) := by
  unfold seats hubDim
  apply le_antisymm <;> apply a.walk_le <;> (first
                                             | (suffices q0 : ∀ {p : Stage} (M : Mask p) (z x : Slot p), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → Seat M x → Basket.roof (Basket.load M) z from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   let q4 := fixed Stage
                                                   let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                                                   let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q8
                                                   let q22 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q9 q8 M
                                                   let q23 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
                                                   have q28 := fun (q11 : ShelfModel.Stage) => have q26 := (fun (q12 : ShelfModel.Sample → Stage) (q13 : Rep q11 p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Stage) q4 _ p _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q14 :); have q25 := (fun (q16 : Reidx q11)
                                                     (q17 : (i : ShelfModel.Sample) → Mask (q12 (q16.run i))) (q18 : Rep q16.stage M q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q12 (q16.run i))
                                                     (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q13 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) q9 _ M _ q17 q19 q18 :);
                                                     have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q19 :); have q24 := (@Transfer.Prog.fits q16.stage ((ρ : (_ : PUnit.{1}) × Stage) × Mask ρ.2) (fun ρ =>
                                                     Slot ρ.1.2 → Prop) (fun ρ => Seat ρ.2) q22 q23 (fun i => ⟨⟨PUnit.unit, q12 (q16.run i)⟩, q17 i⟩) q20 q21 :); (Transfer.doneBase q16.stage _ q24 :) :);
                                                     (Transfer.discharge _ _ _ _ _ q15 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Stage) q26 :)
                                                   have q31 := Transfer.doneClose _ _ q28
                                                   let q41 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8
                                                   have q57 := fun (q42 : ShelfModel.Stage) => have q55 := (fun (q43 : ShelfModel.Sample → Stage) (q44 : Rep q42 p q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Stage) q4 _ p _ q43 (@Transfer.Prog.models_empty q42) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q45 :); have q54 := (fun (q47 : Reidx q42)
                                                     (q48 : (i : ShelfModel.Sample) → Mask (q43 (q47.run i))) (q49 : Rep q47.stage M q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q43 (q47.run i))
                                                     (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q44 q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) q9 _ M _ q48 q50 q49 :);
                                                     have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q50 :); have q53 := (@Transfer.Prog.fits q47.stage ((ρ : (_ : PUnit.{1}) × Stage) × Mask ρ.2) (fun ρ => Basket ρ.1.2)
                                                     (fun ρ => Basket.load ρ.2) q22 q41 (fun i => ⟨⟨PUnit.unit, q43 (q47.run i)⟩, q48 i⟩) q51 q52 :); (Transfer.doneBase q47.stage _ q53 :) :); (Transfer.discharge _ _ _ _ _ q46 q54 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Stage) q55 :)
                                                   have q58 := Transfer.doneClose _ _ q57
                                                   let q59 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask ρ.2) (fun ρ => Basket ρ.1.2) (fun ρ => Basket.load ρ.2) q22 q41 q58
                                                   have q67 := fun (q33 : ShelfModel.Stage) => have q65 := (fun (q34 : ShelfModel.Sample → Stage) (q35 : Rep q33 p q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Stage) q4 _ p _ q34 (@Transfer.Prog.models_empty q33) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q36 :); have q64 := (fun (q38 : Reidx q33)
                                                     (q39 : (i : ShelfModel.Sample) → Basket (q34 (q38.run i))) (q40 : Rep q38.stage q59 q39) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q34 (q38.run i))
                                                     (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q35 q38) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q41 _ q59 _ q39 q60 q40 :);
                                                     have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q60 :); have q63 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) _ q23 _ q61 q62 :);
                                                     (Transfer.doneBase q38.stage _ q63 :) :); (Transfer.discharge _ _ _ _ _ q37 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type Stage) q65 :)
                                                   let q70 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q41 q8 q59
                                                   have q71 := Transfer.doneClose _ _ q67
                                                   have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q77 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Mask (q2
                                                     (q5.run i))) (q7 : Rep q5.stage M q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
                                                     (Rep.reidx q3 q5) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) q9 _ M _ q6 q10 q7 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (Transfer.doneClose _ _ q28) _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q23 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask ρ.2) (fun ρ =>
                                                     Slot ρ.1.2 → Prop) (fun ρ => Seat ρ.2) q22 q23 q31) _ (fun i => Seat (q6 i)) q10 q30 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q41 _ q59 _ (fun i => Basket.load
                                                     (q6 i)) q10 (@Transfer.Prog.rep_read _ _ _ _ q22 q41 q58 _ q29) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q68 :);
                                                     have q72 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q23 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2) (fun ρ =>
                                                     Basket.roof ρ.2) q70 q23 q71) _ (fun i => Basket.roof (Basket.load (q6 i))) q32 q69 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                     ∀ (z x : Slot ρ.1.1.2), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → ρ.1.2 x → ρ.2 z) _ _ q72 :); have q75 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 (q5.run q74))
                                                     (q6 q74) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q73 q75) :) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q78 :); (Transfer.discharge _ _ _ _ _ q79 q77 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q80 :)
                                                   exact Transfer.doneClose _ _ q82); clear p a loaded M; intro p M)
                                             | (suffices q0 : ∀ {p : Stage} (M : Mask p) (z x : Slot p), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → Basket.roof (Basket.load M) x → Seat M z from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                   let q17 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q7
                                                   let q18 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q7) q7 M
                                                   have q34 := fun (q19 : ShelfModel.Stage) => have q32 := (fun (q20 : ShelfModel.Sample → Stage) (q21 : Rep q19 p q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                     (fixed Stage) _ p _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q22 :); have q31 := (fun (q24 : Reidx q19)
                                                     (q25 : (i : ShelfModel.Sample) → Mask (q20 (q24.run i))) (q26 : Rep q24.stage M q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q20
                                                     (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q21 q24) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q27 :);
                                                     have q29 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q7) _ M _ q25 q27 q26 :);
                                                     have q30 := (Transfer.Prog.fits _ (fun ρ => Basket ρ.1.2) (fun ρ => Basket.load ρ.2) _ q17 _ q29 q28 :); (Transfer.doneBase q24.stage _ q30 :) :);
                                                     (Transfer.discharge _ _ _ _ _ q23 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Stage) q32 :)
                                                   have q35 := Transfer.doneClose _ _ q34
                                                   let q36 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask ρ.2) (fun ρ => Basket ρ.1.2) (fun ρ => Basket.load ρ.2) q18 q17 q35
                                                   let q40 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
                                                   have q45 := fun (q9 : ShelfModel.Stage) => have q43 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                     (fixed Stage) _ p _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q12 :); have q42 := (fun (q14 : Reidx q9)
                                                     (q15 : (i : ShelfModel.Sample) → Basket (q10 (q14.run i))) (q16 : Rep q14.stage q36 q15) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q10
                                                     (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q11 q14) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q17 _ q36 _ q15 q37 q16 :);
                                                     have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q37 :); have q41 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) _ q40 _ q38 q39 :);
                                                     (Transfer.doneBase q14.stage _ q41 :) :); (Transfer.discharge _ _ _ _ _ q13 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q43 :)
                                                   let q48 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q17 q7 q36
                                                   have q49 := Transfer.doneClose _ _ q45
                                                   have q66 := fun (q51 : ShelfModel.Stage) => have q64 := (fun (q52 : ShelfModel.Sample → Stage) (q53 : Rep q51 p q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                     (fixed Stage) _ p _ q52 (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q54 :); have q63 := (fun (q56 : Reidx q51)
                                                     (q57 : (i : ShelfModel.Sample) → Mask (q52 (q56.run i))) (q58 : Rep q56.stage M q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q52
                                                     (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q53 q56) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q59 :);
                                                     have q61 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q7) _ M _ q57 q59 q58 :);
                                                     have q62 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat ρ.2) _ q40 _ q61 q60 :); (Transfer.doneBase q56.stage _ q62 :) :);
                                                     (Transfer.discharge _ _ _ _ _ q55 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type Stage) q64 :)
                                                   have q68 := Transfer.doneClose _ _ q66
                                                   have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q74 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Mask (q2
                                                     (q4.run i))) (q6 : Rep q4.stage M q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                     (Rep.reidx q3 q4) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q17 _ q36 _ (fun i => Basket.load (q5 i)) q8 (@Transfer.Prog.rep_read _ _ _ _ q18 q17 q35 _
                                                     (@Transfer.Prog.models_push _ _ _ _ q7 M _ q5 q8 q6)) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q46 :); have q50 := (Transfer.Prog.models_push _
                                                     (fun ρ => Scope ρ.2) q40 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) q48 q40 q49) _ (fun i => Basket.roof
                                                     (Basket.load (q5 i))) q8 q47 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ (@Transfer.Prog.models_push _ _ _ _ q7 M _ q5 q8 q6) :);
                                                     have q69 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q40 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ =>
                                                     Seat ρ.2) q18 q40 q68) _ (fun i => Seat (q5 i)) q50 q67 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                     ∀ (z x : Slot ρ.1.1.2), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → ρ.1.2 x → ρ.2 z) _ _ q69 :); have q72 := (fun (q71 : ShelfModel.Sample) => @q0 (q2 (q4.run q71))
                                                     (q5 q71) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q70 q72) :) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q75 :); (Transfer.discharge _ _ _ _ _ q76 q74 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q77 :)
                                                   exact Transfer.doneClose _ _ q79); clear p a loaded M; intro p M)) <;>
    intro z x eq ne <;> rw [Seat,Basket.roof_load,eq] <;> grind

set_option maxHeartbeats 4000000 in
private theorem hub_all :
    a.hubDim (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Finset (Share (delta% ρ.2))) (fun ρ => Finset.univ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
      ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                  exact Transfer.doneClose _ _ q8))) = 1/2 := by
  let P : Window p := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot (delta% ρ.2) → Prop) (fun ρ x => Slot.house x = false) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => Slot.house x = false) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                           exact Transfer.doneClose _ _ q8))
  let Q : Window p := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (fun ρ => Basket.roof Finset.univ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.2) (fun ρ => Basket.roof Finset.univ) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                             (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                           exact Transfer.doneClose _ _ q8))
  have eq : (a.view P).dim = (a.view Q).dim := by
    apply le_antisymm <;> apply a.walk_le <;> unfold P Q <;> (first
                                                              | (suffices q0 : ∀ {p : Stage} (z x : Slot p), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → (fun x => Slot.house x = false) x → Basket.roof Finset.univ z from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    let q4 := fixed Stage
                                                                    let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                                                                    let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10
                                                                    have q15 := fun (q6 : ShelfModel.Stage) => have q13 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stage) q4 _ p _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => Slot.house x = false) _ q11 _ q9
                                                                      (@Transfer.Prog.rep_readType q6 _ _ _ _ q9) :); (Transfer.doneBase q6 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stage) q13 :)
                                                                    have q17 := Transfer.doneClose _ _ q15
                                                                    have q27 := fun (q19 : ShelfModel.Stage) => have q25 := (fun (q20 : ShelfModel.Sample → Stage) (q21 : Rep q19 p q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stage) q4 _ p _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.fits _
                                                                      (fun ρ => Scope ρ.2) (fun ρ => Basket.roof Finset.univ) _ q11 _ q22 q23 :); (Transfer.doneBase q19 _ q24 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Stage) q25 :)
                                                                    have q29 := Transfer.doneClose _ _ q27
                                                                    have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q5 :);
                                                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q11 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop) (fun ρ x =>
                                                                      Slot.house x = false) q10 q11 q17) _ (fun i x => Slot.house x = false) q5 q16 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q5 :);
                                                                      have q30 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q11 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (fun ρ =>
                                                                      Basket.roof Finset.univ) q10 q11 q29) _ (fun i => Basket.roof Finset.univ) q18 q28 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                      ∀ (z x : Slot ρ.1.1.2), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → ρ.1.2 x → ρ.2 z) _ _ q30 :); have q33 := (Transfer.finish _ _ q31 (fun
                                                                      (q32 : ShelfModel.Sample) => @q0 (q2 q32)) :); (Transfer.doneBase q1 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q34 :)
                                                                    exact Transfer.doneClose _ _ q36); clear p a hub_all P Q; intro p)
                                                              | (suffices q0 : ∀ {p : Stage} (z x : Slot p), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → Basket.roof Finset.univ x → (fun x => Slot.house x = false) z from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    let q4 := fixed Stage
                                                                    let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                                                                    let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10
                                                                    have q15 := fun (q6 : ShelfModel.Stage) => have q13 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stage) q4 _ p _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.2) (fun ρ => Basket.roof Finset.univ) _ q11 _ q9
                                                                      (@Transfer.Prog.rep_readType q6 _ _ _ _ q9) :); (Transfer.doneBase q6 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stage) q13 :)
                                                                    have q17 := Transfer.doneClose _ _ q15
                                                                    have q27 := fun (q19 : ShelfModel.Stage) => have q25 := (fun (q20 : ShelfModel.Sample → Stage) (q21 : Rep q19 p q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stage) q4 _ p _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.fits _
                                                                      (fun ρ => Slot ρ.2 → Prop) (fun ρ x => Slot.house x = false) _ q11 _ q22 q23 :); (Transfer.doneBase q19 _ q24 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Stage) q25 :)
                                                                    have q29 := Transfer.doneClose _ _ q27
                                                                    have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q5 :);
                                                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q11 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (fun ρ =>
                                                                      Basket.roof Finset.univ) q10 q11 q17) _ (fun i => Basket.roof Finset.univ) q5 q16 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q5 :);
                                                                      have q30 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q11 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop) (fun ρ x =>
                                                                      Slot.house x = false) q10 q11 q29) _ (fun i x => Slot.house x = false) q18 q28 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                      ∀ (z x : Slot ρ.1.1.2), Slot.node x = Slot.node z → Slot.house x ≠ Slot.house z → ρ.1.2 x → ρ.2 z) _ _ q30 :); have q33 := (Transfer.finish _ _ q31 (fun
                                                                      (q32 : ShelfModel.Sample) => @q0 (q2 q32)) :); (Transfer.doneBase q1 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q34 :)
                                                                    exact Transfer.doneClose _ _ q36); clear p a hub_all P Q; intro p)) <;>
      simp only [Basket.roof_all] <;> grind
  have g : 1 = (a.view P).dim + (a.view Q).dim := by
    rw [←a.length, ←Sub.dim_top, ←a.view_top (P:=Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot (delta% ρ.2) → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
      (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                        (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) _ (Transfer.Prog.readType
                                                        ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :);
                                                        (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                      exact Transfer.doneClose _ _ q8))) (by (suffices q0 : ∀ {p : Stage} (i : Slot p), (fun x => True) i from (by
                                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                                 let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                                                                 let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q9
                                                                                                 have q14 := fun (q5 : ShelfModel.Stage) => have q12 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) =>
                                                                                                   have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :);
                                                                                                   have q11 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) _ q10 _ q8 (@Transfer.Prog.rep_readType q5 _ _ _ _ q8) :);
                                                                                                   (Transfer.doneBase q5 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q12 :)
                                                                                                 have q16 := Transfer.doneClose _ _ q14
                                                                                                 have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) =>
                                                                                                   have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                   have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q4 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                   Scope ρ.2) q10 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) q9 q10 q16) _ (fun i x =>
                                                                                                   True) q4 q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.2), ρ.2 i) _ _ q17 :);
                                                                                                   have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => @q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :);
                                                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                                                                                                 exact Transfer.doneClose _ _ q23); clear p a hub_all P Q eq; intro p); simp)]
    apply a.dim_add <;> unfold P Q <;> (first
                                        | (suffices q0 : ∀ {p : Stage} (i : Slot p), (fun x => True) i ↔ (fun x => Slot.house x = false) i ∨ Basket.roof Finset.univ i from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q4 := fixed Stage
                                              let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                                              let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10
                                              have q15 := fun (q6 : ShelfModel.Stage) => have q13 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q7
                                                (@Transfer.Prog.models_empty q6) q8 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) _ q11 _ q9 (@Transfer.Prog.rep_readType q6 _ _ _ _ q9) :);
                                                (Transfer.doneBase q6 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stage) q13 :)
                                              have q17 := Transfer.doneClose _ _ q15
                                              have q27 := fun (q19 : ShelfModel.Stage) => have q25 := (fun (q20 : ShelfModel.Sample → Stage) (q21 : Rep q19 p q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q20
                                                (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x =>
                                                Slot.house x = false) _ q11 _ q22 q23 :); (Transfer.doneBase q19 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Stage) q25 :)
                                              have q29 := Transfer.doneClose _ _ q27
                                              have q39 := fun (q31 : ShelfModel.Stage) => have q37 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q32
                                                (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.2) (fun ρ =>
                                                Basket.roof Finset.univ) _ q11 _ q34 q35 :); (Transfer.doneBase q31 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q37 :)
                                              have q41 := Transfer.doneClose _ _ q39
                                              have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q5 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q11 _
                                                (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop) (fun ρ x => True) q10 q11 q17) _ (fun i x => True) q5 q16 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (Transfer.doneClose _ _ q27) _ q5 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q11 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop) (fun ρ x =>
                                                Slot.house x = false) q10 q11 q29) _ (fun i x => Slot.house x = false) q18 q28 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q5 :);
                                                have q42 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q11 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (fun ρ => Basket.roof Finset.univ) q10 q11 q41) _
                                                (fun i => Basket.roof Finset.univ) q30 q40 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q42 :);
                                                have q45 := (Transfer.finish _ _ q43 (fun (q44 : ShelfModel.Sample) => @q0 (q2 q44)) :); (Transfer.doneBase q1 _ q45 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q46 :)
                                              exact Transfer.doneClose _ _ q48); clear p a hub_all P Q eq; intro p)
                                        | (suffices q0 : ∀ {p : Stage} (i : Slot p), (fun x => Slot.house x = false) i → ¬Basket.roof Finset.univ i from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q4 := fixed Stage
                                              let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                                              let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10
                                              have q15 := fun (q6 : ShelfModel.Stage) => have q13 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q7
                                                (@Transfer.Prog.models_empty q6) q8 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.2 → Prop) (fun ρ x => Slot.house x = false) _ q11 _ q9
                                                (@Transfer.Prog.rep_readType q6 _ _ _ _ q9) :); (Transfer.doneBase q6 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stage) q13 :)
                                              have q17 := Transfer.doneClose _ _ q15
                                              have q27 := fun (q19 : ShelfModel.Stage) => have q25 := (fun (q20 : ShelfModel.Sample → Stage) (q21 : Rep q19 p q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q20
                                                (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.2) (fun ρ =>
                                                Basket.roof Finset.univ) _ q11 _ q22 q23 :); (Transfer.doneBase q19 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Stage) q25 :)
                                              have q29 := Transfer.doneClose _ _ q27
                                              have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q5 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q11 _
                                                (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Slot ρ.2 → Prop) (fun ρ x => Slot.house x = false) q10 q11 q17) _ (fun i x => Slot.house x = false) q5 q16 :);
                                                have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q5 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q11 _ (Transfer.Prog.read
                                                ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (fun ρ => Basket.roof Finset.univ) q10 q11 q29) _ (fun i => Basket.roof Finset.univ) q18 q28 :); have q31 := (Transfer.Prog.tr_readProp _
                                                (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ¬ρ.2 i) _ _ q30 :); have q33 := (Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) => @q0 (q2 q32)) :); (Transfer.doneBase q1 _ q33 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q34 :)
                                              exact Transfer.doneClose _ _ q36); clear p a hub_all P Q eq; intro p)) <;> simp only [Basket.roof_all] <;> grind
  have same : a.hubDim (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Finset (Share (delta% ρ.2))) (fun ρ => Finset.univ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                            exact Transfer.doneClose _ _ q8))) = (a.view Q).dim := by
    unfold hubDim Q
    congr 2
    (suffices q0 : ∀ {p : Stage}, Eq (α := Scope p) (Basket.roof Finset.univ) (Basket.roof Finset.univ) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q10
        have q20 := fun (q12 : ShelfModel.Stage) => have q18 := (fun (q13 : ShelfModel.Sample → Stage) (q14 : Rep q12 p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q13
          (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) _ q11 _ q15 q16 :);
          (Transfer.doneBase q12 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stage) q18 :)
        have q21 := Transfer.doneClose _ _ q20
        let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) q10 q11 q21
        let q26 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10
        have q33 := fun (q4 : ShelfModel.Stage) => have q31 := (fun (q5 : ShelfModel.Sample → Stage) (q6 : Rep q4 p q5) => have q28 := (fun (q7 : Reidx q4) (q8 : (i : ShelfModel.Sample) → Basket (q5 (q7.run i)))
          (q9 : Rep q7.stage q22 q8) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q11 _ q22 _ q8 q23 q9 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q23 :); have q27 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2) (fun ρ =>
          Basket.roof ρ.2) _ q26 _ q24 q25 :); (Transfer.doneBase q7.stage _ q27 :) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q5 (@Transfer.Prog.models_empty q4) q6 :);
          have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q29 :); (Transfer.discharge _ _ _ _ _ q30 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Stage) q31 :)
        have q45 := fun (q37 : ShelfModel.Stage) => have q43 := (fun (q38 : ShelfModel.Sample → Stage) (q39 : Rep q37 p q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q38
          (@Transfer.Prog.models_empty q37) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.2) (fun ρ => Basket.roof Finset.univ) _ q26 _ q40 q41 :);
          (Transfer.doneBase q37 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 Type Stage) q43 :)
        have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q11 _ q22 _ (fun i => Finset.univ) q34 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q34) :);
          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q35 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q34 :); have q48 := (Transfer.finish _ _
          (Transfer.tr_eq _ _ _ _ _ _ q36 q46) (fun (q47 : ShelfModel.Sample) => @q0 (q2 q47)) :); (Transfer.doneBase q1 _ q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q49 :)
        exact Transfer.doneClose _ _ q51); clear p a hub_all P Q eq g; intro p); rfl
  rw [same]
  linarith

private def dens (s : Baskets p) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Basket.density (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket
  (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) s) (fixed ℝ) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Basket (q2
                                                (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _
                                                (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q11 :); (Transfer.discharge _ _ _ _ _ q12 q10 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q13 :)
                                              exact Transfer.doneClose _ _ q15))

private theorem den_bd (s : Baskets p) : 0 ≤ dens s ∧ dens s ≤ 1 := by
  (suffices q0 : ∀ {p : Stage} (s : Basket p), 0 ≤ Basket.density s ∧ Basket.density s ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q17 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Basket (q9 (q11.run i)))
        (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p)) _ s _ q12 q14 q13 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _ (fixed ℝ) _ q15 (@Transfer.tr_std q11.stage Type ℝ) :);
        (Transfer.doneBase q11.stage _ q16 :) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Basket ρ.2) _ _ q18 :); (Transfer.discharge _ _ _ _ _ q19 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q20 :)
      have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Basket (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
        Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q23 q6 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (dens s) _ (fun i => Basket.density (q5 i)) q7 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (dens s) _ (fun i => Basket.density (q5 i)) (@Transfer.Prog.models_empty q4.stage) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _
        (fun i => 1) q28 (@Transfer.tr_std q4.stage ℝ 1) :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run q31)) (q5 q31) :);
        have q33 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q27 q30) q32 :); (Transfer.doneBase q4.stage _ q33 :) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q35 :); (Transfer.discharge _ _ _ _ _ q36 q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q37 :)
      exact Transfer.doneClose _ _ q39); clear p den_bd s; intro p s); exact Basket.density_bound s

private theorem den_mod (G : Scale) (s : Baskets p) : G.Mod (dens s) := by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := dens s
                                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                            let q6 := Tropic.Step.one q5
                                                                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                            have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2
                                                                              (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
                                                                            have q11 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (And.right (@den_bd p s))
                                                                            have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                                              Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
                                                                            have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                                              Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
                                                                            have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) })
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                            have q24 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (And.left
                                                                              (@den_bd p s)) q15 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q16 :) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) =>
                                                                              have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
                                                                              (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                                                              (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                                              Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :);
                                                                              have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q12 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5
                                                                              (Scale.v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q20 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                                            exact Classical.byContradiction q24)

private def deficit (s : Baskets p) := a.hubDim s - G.res' (dens s) (den_mod G s)

private theorem bounded (s : Baskets p) : |a.deficit s| ≤ 1 := by
  have l : 0 ≤ G.res (dens s) := by
    rw [← G.res_zero,Scale.res_le_iff G.mod_zero (den_mod G s)]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := 0 - dens s
     let q5 := Tropic.Step.zero q3
     let q6 := max q4 0
     let q7 := Tropic.Op.sub q3 q6 q4
     let q8 := Tropic.Op.sub q3 q6 q5
     let q9 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => dens s) fun h => q5)) (Tropic.fork q3 3 (fun h => q7) (Tropic.fork q3 4 (fun h => q6) fun h => q8)) }
     have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 0 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 4 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q4)
     have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 5 q8 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 4 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
     have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 0 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 (dens s) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q5 13 rfl rfl) (Tropic.Op.subRow q3 q5 (dens s))
     have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q12
     have q15 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q3 q9 1 (dens s) 13 rfl rfl) (And.left (@den_bd p s))
     have q17 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q3 q9 2 q5 13 rfl rfl) rfl
     let q22 := Tropic.Step.one q3
     have q26 := fun (q24 : Tropic.Good q3 false false q22) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
     have q42 := fun (q1 : ¬AlmostLE (Scale.v G) 0 (dens s)) => have q23 := (fun (q21 : ¬Tropic.Cmp q3 (Scale.v G) q22 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q23) q26 :); have q29 := (fun (q16 : ¬Tropic.Good q3 false false q7) => have q18 := (Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q3 q9 5 q8 13 rfl rfl) (Tropic.Op.maxComp q3 q4 q5 q16) :);
       have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 2)) q17 (Tropic.Pack.spot (Nat.pow 13 5)) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q9 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q19 :);
       (Tropic.Lin.finish q3 q9 false q6 false (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q3 q9 4 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
       (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5)))) q20 0 (@Tropic.checked q3 q9 _ 13 rfl rfl) q27 :) :);
       have q30 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q29) :); have q31 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q9 3 q7 13 rfl rfl) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 13 1)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q14) _ q32 :); have q40 := (fun (q34 : Tropic.Good q3 true true q8) =>
       have q35 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q3 q4 q5) q34 :); have q36 := (Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q3 q9 5 q8 13 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 13 2)) q17 (Tropic.Pack.spot (Nat.pow 13 5)) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q9 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q37 :); (Tropic.Lin.finish q3 q9 false q6 false (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.spot_intro q3 q9 4 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5)))) q38 0 (@Tropic.checked q3 q9 _ 13 rfl rfl) q27 :) :);
       (Tropic.Lin.finish q3 q9 true q8 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q33 0 (@Tropic.checked q3 q9 _ 13 rfl rfl) q40 :)
     exact Classical.byContradiction q42)
  have h : G.res (dens s) ≤ 1 := by
    rw [← G.res_one,Scale.res_le_iff (den_mod G s) G.mod_one]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := dens s - 1
     let q5 := max q4 0
     let q6 := Tropic.Step.zero q3
     let q7 := Tropic.Op.sub q3 q5 q6
     let q8 := Tropic.Op.sub q3 q5 q4
     let q9 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q6) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => q8) fun h => q4)) }
     have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q9 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q6)
     have q11 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q10)
     have q12 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q9 1 q6 11 rfl rfl) rfl
     let q15 := Tropic.Step.one q3
     have q19 := fun (q17 : Tropic.Good q3 false false q15) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q17)
     have q22 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q3 q9 _ (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 3 q8 11 rfl rfl) q4 _ (@Tropic.spot_intro q3 q9 4 q4 11 rfl rfl) q5 _
       (Tropic.spot_intro q3 q9 2 q5 11 rfl rfl) (@Tropic.Op.subRow q3 q5 q4)) _ (Tropic.Lin.rzNeg _ _ _ q10))
     have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
     have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q9 1 q6 11 rfl rfl) q23
     have q25 := Tropic.Lin.plus q3 q9 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) q22 (Tropic.Pack.spot (Nat.pow 11 1)) q24
     have q26 := @Iff.mp (dens s ≤ 1) (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (dens s) q15) (And.right (@den_bd p s))
     have q27 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q9 4 q4 11 rfl rfl) q26
     have q37 := fun (q21 : ¬Tropic.Good q3 false false q7) => have q29 := (fun (q28 : ¬Tropic.Good q3 false false q8) => q21 (Tropic.Op.maxComp q3 q4 q6 q28) :); have q30 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q29) :);
       have q31 := (Tropic.Lin.ofGood q3 q9 true q7 true q8 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q3 q9 3 q8 11 rfl rfl) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q27
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q31 :); have q35 := (fun (q33 : Tropic.Good q3 true true q7) => have q34 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q6) q33 :); (q21 q34 :) :);
       (Tropic.Lin.finish q3 q9 true q7 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q3 q9 0 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
          (Tropic.Lin.plus _ _ _ _ _ q25 _ q32) 0 (@Tropic.checked q3 q9 _ 11 rfl rfl) q35 :)
     have q43 := fun (q1 : ¬AlmostLE (Scale.v G) (dens s) 1) => have q16 := (fun (q14 : ¬Tropic.Cmp q3 (Scale.v G) q15 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q20 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q16) q19 :); have q39 := (fun (q13 : Tropic.Cmp q3 (Tropic.Step.two q3) q5 q7) => Tropic.Step.cmp_link _ _ _ _ q13 q20 (Classical.byContradiction q37) :);
       have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q9 0 q7 11 rfl rfl) q39 :); have q41 := (@Tropic.Lin.plus.{0} q3 q9 false q5 (Tropic.Pack.spot (Nat.pow 11 1)) q12 (Tropic.Pack.spot (Nat.pow 11 0)) q40 :);
       (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q41) 0 (@Tropic.checked q3 q9 _ 11 rfl rfl) q20 :)
     exact Classical.byContradiction q43)
  have l' : 0 ≤ a.hubDim s := Sub.dim_nonneg _
  have h' : a.hubDim s ≤ 1 := (Sub.dim_le _).trans_eq a.length
  rw [deficit,Scale.res',abs_le]
  constructor <;> linarith

private theorem total_zero : a.deficit (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Finset (Share (delta% ρ.2))) (fun ρ => Finset.univ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                              Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                            exact Transfer.doneClose _ _ q8))) = 0 := by
  rw [deficit,hub_all,Scale.res']
  have e : dens (p:=p) (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Finset (Share (delta% ρ.2))) (fun ρ => Finset.univ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                            exact Transfer.doneClose _ _ q8))) = 1/2 := by (suffices q0 : ∀ {p : Stage}, Basket.density (p := p) Finset.univ = OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2) from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                                               let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q10
                                                                               have q20 := fun (q12 : ShelfModel.Stage) => have q18 := (fun (q13 : ShelfModel.Sample → Stage) (q14 : Rep q12 p q13) => have q15 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Stage) (fixed Stage) _ p _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q15 :);
                                                                                 have q17 := (Transfer.Prog.fits _ (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) _ q11 _ q15 q16 :); (Transfer.doneBase q12 _ q17 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stage) q18 :)
                                                                               have q21 := Transfer.doneClose _ _ q20
                                                                               let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) q10 q11 q21
                                                                               have q31 := fun (q4 : ShelfModel.Stage) => have q29 := (fun (q5 : ShelfModel.Sample → Stage) (q6 : Rep q4 p q5) => have q26 := (fun (q7 : Reidx q4)
                                                                                 (q8 : (i : ShelfModel.Sample) → Basket (q5 (q7.run i))) (q9 : Rep q7.stage q22 q8) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                                 (fixed Stage) _ p _ (fun i => q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Basket ρ.2) q11 _ q22 _ q8 q23 q9 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _ (fixed ℝ) _ q24
                                                                                 (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q25 :) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                                                 (fixed Stage) _ p _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q27 :);
                                                                                 (Transfer.discharge _ _ _ _ _ q28 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Stage) q29 :)
                                                                               have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                               have q36 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2
                                                                               have q42 := fun (q1 : ShelfModel.Stage) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _ q36 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
                                                                                 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) (@Transfer.tr_std q1 ℝ _)) :);
                                                                                 have q40 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                                                 (@Transfer.Prog.models_empty q1) q3 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q11 _ q22 _ (fun i => Finset.univ) q32
                                                                                 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q32) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q33 :);
                                                                                 have q39 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (dens q22) _ _ _ q34 q37) (fun (q38 : ShelfModel.Sample) => @q0 (q2 q38)) :);
                                                                                 (Transfer.doneBase q1 _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q40 :)
                                                                               exact Transfer.doneClose _ _ q42); clear p a total_zero; intro p); exact Basket.density_all _
  rw [e, Scale.res_div G.mod_one (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.one q5
                                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                      have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) fun h => 2 }) 1 2 7 rfl rfl
                                      have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) fun h => 2 }) 0 q6 7 rfl rfl
                                      have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Tropic.Op.castRow q5 2)
                                      have q13 := Tropic.Lin.ofZero q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1)
                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q12)
                                      have q15 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
                                      have q17 := fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) 2 q6) => have q14 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q9) 2 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q14) 0
                                                                                                 (@Tropic.checked q5 _ _ 7 rfl rfl) q15 :)
                                      have q19 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                      have q21 := fun (q1 : ¬Scale.Mod G 2) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.v G) 2 q6 q1) (Tropic.Mag.twoMark q5
                                        (Scale.v G)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q10 q1 q8 _ q18 q19 :); (Tropic.Mag.finish _ _ q20 :)
                                      exact Classical.byContradiction q21)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                 let q8 := Tropic.Step.one q7
                                                                                 have q12 := fun (q10 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q10)
                                                                                 have q14 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => 2) fun h => q8 }) 0 2 7 rfl rfl
                                                                                 have q15 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => 2) fun h => q8 }) 1 q8 7 rfl rfl
                                                                                 have q16 := Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ (Tropic.Op.castRow q7 2)
                                                                                 have q19 := fun (q13 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 2) => have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q16)
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q13) :);
                                                                                   (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q7 _ 1 q8 7 rfl rfl) _ q17 1 (@Tropic.checked q7 _ _ 7 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                                                 have q21 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => 2) fun h => q8 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 7 1))))) 7 rfl rfl
                                                                                 have q23 := fun (q1 : ¬¬Scale.Tiny G 2) => have q5 := (fun (q3 : ¬¬Grow (Scale.v G) 1 2) => have q4 := (@Iff.mpr _ (¬¬Grow (Scale.v G) 1 2) (Iff.refl
                                                                                   (¬Scale.Tiny G 2)) q3 :); (q1 q4 :) :); have q9 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 2) (Iff.refl (¬Grow (Scale.v G) 1 2))
                                                                                   (Classical.byContradiction q5) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q14 (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                   (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q9 q12 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                                                                 exact Classical.byContradiction q23))]
  simp

set_option maxHeartbeats 4000000 in
private theorem adds {s t u : Baskets p} (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) × Basket (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Basket.Adds
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) (fun ρ => Basket (delta% (delta% (delta% ρ.1).1).2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket
  (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) t) u))) :
    a.deficit u = a.deficit s + a.deficit t := by
  have den : dens u = dens s + dens t := by (suffices q0 : ∀ {p : Stage} {s t u : Basket p}, Basket.Adds s t u → Basket.density u = Basket.density s + Basket.density t from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q4 := fixed Stage
                                                let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                                                have q38 := fun (q24 : ShelfModel.Stage) => have q36 := (fun (q25 : ShelfModel.Sample → Stage) (q26 : Rep q24 p q25) => have q33 := (fun (q27 : Reidx q24)
                                                  (q28 : (i : ShelfModel.Sample) → Basket (q25 (q27.run i))) (q29 : Rep q27.stage u q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q25 (q27.run i))
                                                  (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ u _ q28 q30 q29 :); have q32 := (Transfer.Prog.fits _
                                                  (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _ (fixed ℝ) _ q31 (@Transfer.tr_std q27.stage Type ℝ) :); (Transfer.doneBase q27.stage _ q32 :) :); have q34 := (Transfer.Prog.models_push _
                                                  (fun ρ => Stage) q4 _ p _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q34 :);
                                                  (Transfer.discharge _ _ _ _ _ q35 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Stage) q36 :)
                                                have q40 := @instAddHy._proof_1 ℝ Real.instAdd (dens s) (dens t)
                                                have q55 := fun (q41 : ShelfModel.Stage) => have q53 := (fun (q42 : ShelfModel.Sample → Stage) (q43 : Rep q41 p q42) => have q50 := (fun (q44 : Reidx q41)
                                                  (q45 : (i : ShelfModel.Sample) → Basket (q42 (q44.run i))) (q46 : Rep q44.stage s q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q42 (q44.run i))
                                                  (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q43 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ s _ q45 q47 q46 :); have q49 := (Transfer.Prog.fits _
                                                  (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _ (fixed ℝ) _ q48 (@Transfer.tr_std q44.stage Type ℝ) :); (Transfer.doneBase q44.stage _ q49 :) :); have q51 := (Transfer.Prog.models_push _
                                                  (fun ρ => Stage) q4 _ p _ q42 (@Transfer.Prog.models_empty q41) q43 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q51 :);
                                                  (Transfer.discharge _ _ _ _ _ q52 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Stage) q53 :)
                                                have q72 := fun (q58 : ShelfModel.Stage) => have q70 := (fun (q59 : ShelfModel.Sample → Stage) (q60 : Rep q58 p q59) => have q67 := (fun (q61 : Reidx q58)
                                                  (q62 : (i : ShelfModel.Sample) → Basket (q59 (q61.run i))) (q63 : Rep q61.stage t q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q59 (q61.run i))
                                                  (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q60 q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ t _ q62 q64 q63 :); have q66 := (Transfer.Prog.fits _
                                                  (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _ (fixed ℝ) _ q65 (@Transfer.tr_std q61.stage Type ℝ) :); (Transfer.doneBase q61.stage _ q66 :) :); have q68 := (Transfer.Prog.models_push _
                                                  (fun ρ => Stage) q4 _ p _ q59 (@Transfer.Prog.models_empty q58) q60 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q68 :);
                                                  (Transfer.discharge _ _ _ _ _ q69 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type Stage) q70 :)
                                                have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q83 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Basket (q2
                                                  (q5.run i))) (q7 : Rep q5.stage s q6) => have q80 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage t q10) =>
                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                                                  have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q12 :); have q79 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q9.run
                                                  (q14.run i))))) (q16 : Rep q14.stage u q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run (q14.run i))))
                                                  (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ s _ (fun i => q6 (q9.run
                                                  (q14.run i))) q17 (Rep.reidx (Rep.reidx q7 q9) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ t _ (fun i => q10 (q14.run i)) q18 (Rep.reidx q11 q14) :);
                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.1.2) q8 _ u _ q15 q19 q16 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) _ _ q20 :);
                                                  have q78 := (fun (q22 : Reidx q14.stage) (q23 : ∀ (i : ShelfModel.Sample), Basket.Adds (q6 (q9.run (q14.run (q22.run i)))) (q10 (q14.run (q22.run i))) (q15 (q22.run i))) =>
                                                  have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push _ _ _ q8 _ u _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                                                  (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22)) (@Rep.reidx _ q8 _ u q15 q16 q22)) :);
                                                  have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ (@Transfer.Prog.models_push _ _ _ q8 _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                                                  (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22)) (@Rep.reidx _ q8 _ s _ (Rep.reidx (Rep.reidx q7 q9) q14) q22)) :);
                                                  have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (dens s) _ (fun i => Basket.density (q6 (q9.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q56 :);
                                                  have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                                                  (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22)) (@Rep.reidx _ q8 _ t _ (Rep.reidx q11 q14) q22)) :);
                                                  have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (dens t) _ (fun i => Basket.density (q10 (q14.run (q22.run i)))) q57 q73 :); have q75 := (Transfer.tr_eq _ _
                                                  (dens u) _ _ _ q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q74) :); have q77 := (Transfer.finish _ _ q75 (fun (q76 : ShelfModel.Sample) => q0 (q23 q76)) :);
                                                  (Transfer.doneBase q22.stage _ q77 :) :); (Transfer.dischargeProof _ _ _ e _ q21 q78 :) :); (Transfer.discharge _ _ _ _ _ q13 q79 :) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q81 :);
                                                  (Transfer.discharge _ _ _ _ _ q82 q80 :) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                  have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q84 :); (Transfer.discharge _ _ _ _ _ q85 q83 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q86 :)
                                                exact Transfer.doneClose _ _ q88); clear p a adds s t u e; intro p s t u e); exact e.sum
  have dim : a.hubDim u = a.hubDim s + a.hubDim t := by
    apply a.dim_add
    · (suffices q0 : ∀ {p : Stage} {s t u : Basket p}, Basket.Adds s t u → ∀ (i : Slot p), Basket.roof u i ↔ Basket.roof s i ∨ Basket.roof t i from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Stage
          let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8
          let q36 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
          have q41 := fun (q25 : ShelfModel.Stage) => have q39 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q26
            (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q28 :); have q38 := (fun (q30 : Reidx q25) (q31 : (i : ShelfModel.Sample) → Basket (q26 (q30.run i)))
            (q32 : Rep q30.stage u q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q26 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q27 q30) :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ u _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q33 :); have q37 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2)
            (fun ρ => Basket.roof ρ.2) _ q36 _ q34 q35 :); (Transfer.doneBase q30.stage _ q37 :) :); (Transfer.discharge _ _ _ _ _ q29 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q39 :)
          let q45 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q9 q8 u
          have q46 := Transfer.doneClose _ _ q41
          have q63 := fun (q48 : ShelfModel.Stage) => have q61 := (fun (q49 : ShelfModel.Sample → Stage) (q50 : Rep q48 p q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q49
            (@Transfer.Prog.models_empty q48) q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q51 :); have q60 := (fun (q53 : Reidx q48) (q54 : (i : ShelfModel.Sample) → Basket (q49 (q53.run i)))
            (q55 : Rep q53.stage s q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q49 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q50 q53) :);
            have q57 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ s _ q54 q56 q55 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q56 :); have q59 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2)
            (fun ρ => Basket.roof ρ.2) _ q36 _ q57 q58 :); (Transfer.doneBase q53.stage _ q59 :) :); (Transfer.discharge _ _ _ _ _ q52 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type Stage) q61 :)
          let q65 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q9 q8 s
          have q66 := Transfer.doneClose _ _ q63
          have q83 := fun (q68 : ShelfModel.Stage) => have q81 := (fun (q69 : ShelfModel.Sample → Stage) (q70 : Rep q68 p q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q69
            (@Transfer.Prog.models_empty q68) q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q71 :); have q80 := (fun (q73 : Reidx q68) (q74 : (i : ShelfModel.Sample) → Basket (q69 (q73.run i)))
            (q75 : Rep q73.stage t q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q69 (q73.run i)) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q70 q73) :);
            have q77 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ t _ q74 q76 q75 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q76 :); have q79 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2)
            (fun ρ => Basket.roof ρ.2) _ q36 _ q77 q78 :); (Transfer.doneBase q73.stage _ q79 :) :); (Transfer.discharge _ _ _ _ _ q72 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type Stage) q81 :)
          let q85 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q9 q8 t
          have q86 := Transfer.doneClose _ _ q83
          have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q96 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Basket (q2 (q5.run i)))
            (q7 : Rep q5.stage s q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _
            (fun ρ => Basket ρ.2) _ _ q10 :); have q95 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage t q13) => have q92 := (fun (q15 : Reidx q12.stage)
            (q16 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q12.run (q15.run i))))) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run i))))
            (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ s _ (fun i => q6 (q12.run (q15.run i))) q18 (Rep.reidx
            (Rep.reidx q7 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q9 _ t _ (fun i => q13 (q15.run i)) q19 (Rep.reidx q14 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
            Basket ρ.1.1.2) q9 _ u _ q16 q20 q17 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) _ _ q21 :); have q91 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample), Basket.Adds (q6
            (q12.run (q15.run (q23.run i)))) (q13 (q15.run (q23.run i))) (q16 (q23.run i))) => have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ q9 q8 u _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q23)) (@Rep.reidx _ q9 _ u q16 q17 q23)) :); have q43 := (Rep.reidx
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q23 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q43 :);
            have q47 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q36 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) q45 q36 q46) _ (fun i => Basket.roof (q16
            (q23.run i))) q44 q42 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ (@Transfer.Prog.models_push _ _ _ q9 q8 s _ _ q44 (@Rep.reidx _ q9 _ s _ (Rep.reidx (Rep.reidx q7 q12) q15) q23)) :);
            have q67 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q36 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) q65 q36 q66) _ (fun i => Basket.roof (q6
            (q12.run (q15.run (q23.run i))))) q47 q64 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _ (@Transfer.Prog.models_push _ _ _ q9 q8 t _ _ q44 (@Rep.reidx _ q9 _ t _ (Rep.reidx q14 q15) q23)) :);
            have q87 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q36 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) q85 q36 q86) _ (fun i => Basket.roof (q13
            (q15.run (q23.run i)))) q67 q84 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q87 :); have q90 := (Transfer.finish _ _ q88 (fun (q89 : ShelfModel.Sample) => q0
            (q24 q89)) :); (Transfer.doneBase q23.stage _ q90 :) :); (Transfer.dischargeProof _ _ _ e _ q22 q91 :) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i)))
            (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q93 :); (Transfer.discharge _ _ _ _ _ q94 q92 :) :);
            (Transfer.discharge _ _ _ _ _ q11 q95 :) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Basket ρ.2) _ _ q97 :); (Transfer.discharge _ _ _ _ _ q98 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q99 :)
          exact Transfer.doneClose _ _ q101); clear p a adds s t u e den; intro p s t u e); exact e.cover
    · (suffices q0 : ∀ {p : Stage} {s t u : Basket p}, Basket.Adds s t u → ∀ (i : Slot p), Basket.roof s i → ¬Basket.roof t i from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Stage
          let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8
          let q36 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
          have q41 := fun (q25 : ShelfModel.Stage) => have q39 := (fun (q26 : ShelfModel.Sample → Stage) (q27 : Rep q25 p q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q26
            (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q28 :); have q38 := (fun (q30 : Reidx q25) (q31 : (i : ShelfModel.Sample) → Basket (q26 (q30.run i)))
            (q32 : Rep q30.stage s q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q26 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q27 q30) :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ s _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q33 :); have q37 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2)
            (fun ρ => Basket.roof ρ.2) _ q36 _ q34 q35 :); (Transfer.doneBase q30.stage _ q37 :) :); (Transfer.discharge _ _ _ _ _ q29 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Stage) q39 :)
          let q45 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q9 q8 s
          have q46 := Transfer.doneClose _ _ q41
          have q63 := fun (q48 : ShelfModel.Stage) => have q61 := (fun (q49 : ShelfModel.Sample → Stage) (q50 : Rep q48 p q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q49
            (@Transfer.Prog.models_empty q48) q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q51 :); have q60 := (fun (q53 : Reidx q48) (q54 : (i : ShelfModel.Sample) → Basket (q49 (q53.run i)))
            (q55 : Rep q53.stage t q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q49 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q50 q53) :);
            have q57 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ t _ q54 q56 q55 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q56 :); have q59 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2)
            (fun ρ => Basket.roof ρ.2) _ q36 _ q57 q58 :); (Transfer.doneBase q53.stage _ q59 :) :); (Transfer.discharge _ _ _ _ _ q52 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type Stage) q61 :)
          let q65 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q9 q8 t
          have q66 := Transfer.doneClose _ _ q63
          have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q76 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Basket (q2 (q5.run i)))
            (q7 : Rep q5.stage s q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _
            (fun ρ => Basket ρ.2) _ _ q10 :); have q75 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage t q13) => have q72 := (fun (q15 : Reidx q12.stage)
            (q16 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q12.run (q15.run i))))) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run i))))
            (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ s _ (fun i => q6 (q12.run (q15.run i))) q18 (Rep.reidx
            (Rep.reidx q7 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q9 _ t _ (fun i => q13 (q15.run i)) q19 (Rep.reidx q14 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
            Basket ρ.1.1.2) q9 _ u _ q16 q20 q17 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) _ _ q21 :); have q71 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample), Basket.Adds (q6
            (q12.run (q15.run (q23.run i)))) (q13 (q15.run (q23.run i))) (q16 (q23.run i))) => have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ q9 q8 s _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q23)) (@Rep.reidx _ q9 _ s _ (Rep.reidx
            (Rep.reidx q7 q12) q15) q23)) :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q23 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run
            (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q36 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2)
            (fun ρ => Basket.roof ρ.2) q45 q36 q46) _ (fun i => Basket.roof (q6 (q12.run (q15.run (q23.run i))))) q44 q42 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _
            (@Transfer.Prog.models_push _ _ _ q9 q8 t _ _ q44 (@Rep.reidx _ q9 _ t _ (Rep.reidx q14 q15) q23)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q36 _ (Transfer.Prog.read
            ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) q65 q36 q66) _ (fun i => Basket.roof (q13 (q15.run (q23.run i)))) q47 q64 :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ¬ρ.2 i) _ _ q67 :); have q70 := (Transfer.finish _ _ q68 (fun (q69 : ShelfModel.Sample) => q0 (q24 q69)) :); (Transfer.doneBase q23.stage _ q70 :) :);
            (Transfer.dischargeProof _ _ _ e _ q22 q71 :) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
            (Rep.reidx q3 q5) q12) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q73 :); (Transfer.discharge _ _ _ _ _ q74 q72 :) :); (Transfer.discharge _ _ _ _ _ q11 q75 :) :);
            have q77 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q77 :);
            (Transfer.discharge _ _ _ _ _ q78 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q79 :)
          exact Transfer.doneClose _ _ q81); clear p a adds s t u e den; intro p s t u e); exact e.disj
  unfold deficit Scale.res'
  rw [den,Scale.res_add (den_mod G s) (den_mod G t),dim]
  abel

private theorem twin {s t : Baskets p} (e : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) (fun ρ => Finset.card (delta% (delta% ρ.1).2) = Finset.card (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) t))) :
    a.deficit s = a.deficit t := by
  have den : dens s = dens t := by
    (suffices q0 : ∀ {p : Stage} {s t : Basket p}, Finset.card s = Finset.card t → Basket.density s = Basket.density t from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
        have q32 := fun (q18 : ShelfModel.Stage) => have q30 := (fun (q19 : ShelfModel.Sample → Stage) (q20 : Rep q18 p q19) => have q27 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Basket (q19 (q21.run i)))
          (q23 : Rep q21.stage s q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q19 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :); have q25 := (Transfer.Prog.models_push _
          (fun ρ => Basket ρ.2) q8 _ s _ q22 q24 q23 :); have q26 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _ (fixed ℝ) _ q25 (@Transfer.tr_std q21.stage Type ℝ) :); (Transfer.doneBase q21.stage _ q26 :) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q28 :);
          (Transfer.discharge _ _ _ _ _ q29 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stage) q30 :)
        have q48 := fun (q34 : ShelfModel.Stage) => have q46 := (fun (q35 : ShelfModel.Sample → Stage) (q36 : Rep q34 p q35) => have q43 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → Basket (q35 (q37.run i)))
          (q39 : Rep q37.stage t q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q35 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q36 q37) :); have q41 := (Transfer.Prog.models_push _
          (fun ρ => Basket ρ.2) q8 _ t _ q38 q40 q39 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _ (fixed ℝ) _ q41 (@Transfer.tr_std q37.stage Type ℝ) :); (Transfer.doneBase q37.stage _ q42 :) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q35 (@Transfer.Prog.models_empty q34) q36 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q44 :);
          (Transfer.discharge _ _ _ _ _ q45 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type Stage) q46 :)
        have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q56 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Basket (q2 (q5.run i))) (q7 : Rep q5.stage s q6) =>
          have q53 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage t q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run
          (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ s _ (fun i => q6 (q9.run i)) q12 (Rep.reidx q7 q9) :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ t _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => Finset.card ρ.1.2 = Finset.card ρ.2) _ _ q14 :); have q52 := (fun (q16 : Reidx q9.stage)
          (q17 : ∀ (i : ShelfModel.Sample), Finset.card (q6 (q9.run (q16.run i))) = Finset.card (q10 (q16.run i))) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ q8 _ s _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q9) q16)) (@Rep.reidx _ q8 _ s _ (Rep.reidx q7 q9) q16)) :);
          have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ (@Transfer.Prog.models_push _ _ _ q8 _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q9) q16)) (@Rep.reidx _ q8 _ t q10 q11 q16)) :); have q51 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (dens s) (dens t) _ _ q33 q49) (fun (q50 : ShelfModel.Sample) => q0
          (q17 q50)) :); (Transfer.doneBase q16.stage _ q51 :) :); (Transfer.dischargeProof _ _ _ e _ q15 q52 :) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i))
          (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q54 :); (Transfer.discharge _ _ _ _ _ q55 q53 :) :); have q57 := (Transfer.Prog.models_push _
          (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q57 :); (Transfer.discharge _ _ _ _ _ q58 q56 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q59 :)
        exact Transfer.doneClose _ _ q61); clear p a twin s t e; intro p s t e)
    rw [Basket.density,Basket.density,e]
  have dim : a.hubDim s = a.hubDim t := a.trade (by (suffices q0 : ∀ {p : Stage} {s t : Basket p}, Finset.card s = Finset.card t → ∃ S, Switch.src S = Basket.roof s ∧ Switch.dst S = Basket.roof t from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        let q4 := fixed Stage
                                                        let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                                                        let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8
                                                        let q33 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q8
                                                        have q38 := fun (q22 : ShelfModel.Stage) => have q36 := (fun (q23 : ShelfModel.Sample → Stage) (q24 : Rep q22 p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Stage) q4 _ p _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q25 :); have q35 := (fun (q27 : Reidx q22)
                                                          (q28 : (i : ShelfModel.Sample) → Basket (q23 (q27.run i))) (q29 : Rep q27.stage s q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q23
                                                          (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q24 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ s _ q28 q30 q29 :);
                                                          have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q30 :); have q34 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) _ q33 _ q31 q32 :);
                                                          (Transfer.doneBase q27.stage _ q34 :) :); (Transfer.discharge _ _ _ _ _ q26 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Stage) q36 :)
                                                        let q40 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q9 q8 s
                                                        have q41 := Transfer.doneClose _ _ q38
                                                        have q58 := fun (q43 : ShelfModel.Stage) => have q56 := (fun (q44 : ShelfModel.Sample → Stage) (q45 : Rep q43 p q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Stage) q4 _ p _ q44 (@Transfer.Prog.models_empty q43) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q46 :); have q55 := (fun (q48 : Reidx q43)
                                                          (q49 : (i : ShelfModel.Sample) → Basket (q44 (q48.run i))) (q50 : Rep q48.stage t q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q44
                                                          (q48.run i)) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q45 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ t _ q49 q51 q50 :);
                                                          have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q51 :); have q54 := (Transfer.Prog.fits _ (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) _ q33 _ q52 q53 :);
                                                          (Transfer.doneBase q48.stage _ q54 :) :); (Transfer.discharge _ _ _ _ _ q47 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type Stage) q56 :)
                                                        let q60 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q9 q8 t
                                                        have q61 := Transfer.doneClose _ _ q58
                                                        have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q68 := (fun (q5 : Reidx q1)
                                                          (q6 : (i : ShelfModel.Sample) → Basket (q2 (q5.run i))) (q7 : Rep q5.stage s q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i))
                                                          (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q10 :); have q67 := (fun (q12 : Reidx q5.stage)
                                                          (q13 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage t q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2
                                                          (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q9 _ s _ (fun i =>
                                                          q6 (q12.run i)) q15 (Rep.reidx q7 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q9 _ t _ q13 q16 q14 :); have q18 := (Transfer.Prog.tr_readProp _
                                                          (fun ρ => Finset.card ρ.1.2 = Finset.card ρ.2) _ _ q17 :); have q66 := (fun (q19 : Reidx q12.stage) (q20 : ∀ (i : ShelfModel.Sample), Finset.card (q6 (q12.run
                                                          (q19.run i))) = Finset.card (q13 (q19.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q19.run i))))
                                                          (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q19) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _
                                                          (@Transfer.Prog.models_push _ _ _ q9 q8 s _ _ q21 (@Rep.reidx _ q9 _ s _ (Rep.reidx q7 q12) q19)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q33 _
                                                          (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) q40 q33 q41) _ (fun i => Basket.roof (q6 (q12.run
                                                          (q19.run i)))) q21 q39 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ (@Transfer.Prog.models_push _ _ _ q9 q8 t _ _ q21
                                                          (@Rep.reidx _ q9 _ t q13 q14 q19)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q33 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2)
                                                          (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) q60 q33 q61) _ (fun i => Basket.roof (q13 (q19.run i))) q42 q59 :); have q63 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                          ∃ S, Switch.src S = ρ.1.2 ∧ Switch.dst S = ρ.2) _ _ q62 :); have q65 := (Transfer.finish _ _ q63 (fun (q64 : ShelfModel.Sample) => q0 (q20 q64)) :);
                                                          (Transfer.doneBase q19.stage _ q65 :) :); (Transfer.dischargeProof _ _ _ e _ q18 q66 :) :); (Transfer.discharge _ _ _ _ _ q11 q67 :) :); have q69 := (Transfer.Prog.models_push _
                                                          (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q69 :);
                                                          (Transfer.discharge _ _ _ _ _ q70 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q71 :)
                                                        exact Transfer.doneClose _ _ q73); clear p a twin s t e den; intro p s t e); exact Basket.exchange e)
  unfold deficit Scale.res'
  rw [den,dim]

set_option maxHeartbeats 4000000 in
private theorem advance {s t u : Baskets p} (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) × Basket (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Basket.Advance
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) (fun ρ => Basket (delta% (delta% (delta% ρ.1).1).2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket
  (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) t) u))) :
    a.deficit u - a.deficit t = a.deficit s := by
  have step :
      (∃ v : Baskets p, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) (fun ρ => Finset.card (delta% (delta% ρ.1).2) = Finset.card (delta% ρ.2)) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
         (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) v)) ∧ 
                                             (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) × Basket (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Basket.Adds
                                                (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2))
                                               (fun ρ => Basket (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                               (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (Transfer.Prog.readType
                                               ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
                                               (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                               (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) t) v) u))) ∨
      (∃ w v : Baskets p, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) (fun ρ => Finset.card (delta% (delta% ρ.1).2) = Finset.card (delta% ρ.2)) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
         (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) w) v)) ∧ 
                                               (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) × Basket (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Basket.Adds
                                                  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2))
                                                 (fun ρ => Basket (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                 (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (Transfer.Prog.readType
                                                 ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
                                                 (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                 (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) u) v) s)) ∧
        (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × Basket (delta% (delta% ρ.1).2)) (fun ρ => Basket.Adds (delta% (delta% ρ.1).2) (delta% ρ.2) Finset.univ) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
          (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) t) w))) := by
    (suffices q0 : ∀ {p : Stage} {s t u : Basket p}, Basket.Advance s t u → (∃ (v : Basket p), Finset.card s = Finset.card v ∧ Basket.Adds t v u) ∨ ∃ (w : Basket p)
       (v : Basket p), Finset.card w = Finset.card v ∧ Basket.Adds u v s ∧ Basket.Adds t w Finset.univ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
        have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q72 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Basket (q2 (q5.run i))) (q7 : Rep q5.stage s q6) =>
          have q69 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage t q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run
          (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q12 :); have q68 := (fun (q14 : Reidx q9.stage)
          (q15 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q9.run (q14.run i))))) (q16 : Rep q14.stage u q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ s _ (fun i => q6 (q9.run (q14.run i))) q17 (Rep.reidx
          (Rep.reidx q7 q9) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ t _ (fun i => q10 (q14.run i)) q18 (Rep.reidx q11 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
          Basket ρ.1.1.2) q8 _ u _ q15 q19 q16 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Advance ρ.1.1.2 ρ.1.2 ρ.2) _ _ q20 :); have q67 := (fun (q22 : Reidx q14.stage) (q23 : ∀ (i : ShelfModel.Sample), Basket.Advance
          (q6 (q9.run (q14.run (q22.run i)))) (q10 (q14.run (q22.run i))) (q15 (q22.run i))) => have q37 := (fun (q24 : Baskets p) (q25 : Reidx q22.stage) (q26 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q9.run (q14.run (q22.run
          (q25.run i))))))) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run (q14.run (q22.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage)
          (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22) q25) :); have q29 := (Rep.reidx (@Rep.reidx _ q8 _ s _ (Rep.reidx (Rep.reidx q7 q9) q14) q22) q25 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ s _ (fun i => q6 (q9.run (q14.run (q22.run (q25.run i))))) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ q24 _ q26 q30 q27 :);
          have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Finset.card ρ.1.2 = Finset.card ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ t _ (fun i => q10 (q14.run (q22.run (q25.run i)))) q28
          (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _ (Rep.reidx q11 q14) q22) q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ q24 _ q26 q33 q27 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
          Basket ρ.1.1.2) q8 _ u _ (fun i => q15 (q22.run (q25.run i))) q34 (@Rep.reidx _ q8 _ u _ (@Rep.reidx _ q8 _ u q15 q16 q22) q25) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) _ _ q35 :);
          (Transfer.tr_and _ _ _ _ q32 q36 :) :); have q38 := (@Transfer.tr_ex q22.stage q8 (fun i => Basket (q2 (q5.run (q9.run (q14.run (q22.run i)))))) (fun v => Transfer.Prog.readProp
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) (fun ρ => Finset.card ρ.1.2 = Finset.card ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q8 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) s) v) ∧ Transfer.Prog.readProp
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) × Basket ρ.1.1.2) (fun ρ => Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) (fun ρ =>
          Basket ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Stage) q4 Transfer.Prog.empty p) t) v) u)) (fun i v => Finset.card (q6 (q9.run (q14.run (q22.run i)))) = Finset.card v ∧ Basket.Adds (q10 (q14.run (q22.run i))) v (q15 (q22.run i))) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22))) q37 :); have q63 := (fun (q39 : Baskets p)
          (q40 : Reidx q22.stage) (q41 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q9.run (q14.run (q22.run (q40.run i))))))) (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i =>
          q2 (q5.run (q9.run (q14.run (q22.run (q40.run i)))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22) q40) :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q43 :); have q61 := (fun (q45 : Baskets p) (q46 : Reidx q40.stage) (q47 : (i : ShelfModel.Sample) → Basket (q2 (q5.run (q9.run (q14.run (q22.run (q40.run
          (q46.run i)))))))) (q48 : Rep q46.stage q45 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q9.run (q14.run (q22.run (q40.run (q46.run i)))))))
          (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22) q40) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
          Basket ρ.2) q8 _ q39 _ (fun i => q41 (q46.run i)) q49 (@Rep.reidx _ q8 _ q39 q41 q42 q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ q45 _ q47 q50 q48 :); have q52 := (Transfer.Prog.tr_readProp _
          (fun ρ => Finset.card ρ.1.2 = Finset.card ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ u _ (fun i => q15 (q22.run (q40.run (q46.run i)))) q49 (@Rep.reidx _ q8 _ u _ (@Rep.reidx _ q8 _ u _
          (@Rep.reidx _ q8 _ u q15 q16 q22) q40) q46) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ q45 _ q47 q53 q48 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.1.2) q8 _ s _ (fun i => q6
          (q9.run (q14.run (q22.run (q40.run (q46.run i)))))) q54 (@Rep.reidx _ q8 _ s _ (@Rep.reidx _ q8 _ s _ (@Rep.reidx _ q8 _ s _ (Rep.reidx (Rep.reidx q7 q9) q14) q22) q40) q46) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ t _ (fun i => q10 (q14.run (q22.run (q40.run (q46.run i))))) q49 (@Rep.reidx _ q8 _ t _ (@Rep.reidx _ q8 _ t _
          (@Rep.reidx _ q8 _ t _ (Rep.reidx q11 q14) q22) q40) q46) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ q39 _ (fun i => q41 (q46.run i)) q57 (@Rep.reidx _ q8 _ q39 q41 q42 q46) :);
          have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Adds ρ.1.2 ρ.2 Finset.univ) _ _ q58 :); (Transfer.tr_and _ _ _ _ q52 (Transfer.tr_and _ _ _ _ q56 q59) :) :); (@Transfer.tr_ex q40.stage q8 (fun i => Basket (q2 (q5.run
          (q9.run (q14.run (q22.run (q40.run i))))))) (fun v => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) (fun ρ => Finset.card ρ.1.2 = Finset.card ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Stage) q4 Transfer.Prog.empty p) q39) v) ∧ Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) × Basket ρ.1.1.2) (fun ρ => Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) (fun ρ => Basket ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q8 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) u) v) s) ∧ Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2)
          (fun ρ => Basket.Adds ρ.1.2 ρ.2 Finset.univ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) t) q39)) (fun i v => Finset.card (q41 i) = Finset.card v ∧ Basket.Adds (q15 (q22.run (q40.run i))) v (q6 (q9.run (q14.run (q22.run
          (q40.run i))))) ∧ Basket.Adds (q10 (q14.run (q22.run (q40.run i)))) (q41 i) Finset.univ) q44 q61 :) :); have q64 := (@Transfer.tr_ex q22.stage q8 (fun i => Basket (q2 (q5.run (q9.run (q14.run (q22.run i)))))) (fun w =>
          ∃ v, Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) (fun ρ => Finset.card ρ.1.2 = Finset.card ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ =>
          Basket ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) w) v) ∧ Transfer.Prog.readProp
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) × Basket ρ.1.1.2) (fun ρ => Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) (fun ρ =>
          Basket ρ.1.1.2) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Stage) q4 Transfer.Prog.empty p) u) v) s) ∧ Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) (fun ρ => Basket.Adds ρ.1.2 ρ.2 Finset.univ) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) t) w))
          (fun i w => ∃ v, Finset.card w = Finset.card v ∧ Basket.Adds (q15 (q22.run i)) v (q6 (q9.run (q14.run (q22.run i)))) ∧ Basket.Adds (q10 (q14.run (q22.run i))) w Finset.univ) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22))) q63 :); have q66 := (Transfer.finish _ _
          (Transfer.tr_or _ _ _ _ q38 q64) (fun (q65 : ShelfModel.Sample) => q0 (q23 q65)) :); (Transfer.doneBase q22.stage _ q66 :) :); (Transfer.dischargeProof _ _ _ e _ q21 q67 :) :); (Transfer.discharge _ _ _ _ _ q13 q68 :) :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q70 :);
          (Transfer.discharge _ _ _ _ _ q71 q69 :) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q73 :);
          (Transfer.discharge _ _ _ _ _ q74 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q75 :)
        exact Transfer.doneClose _ _ q77); clear p a advance s t u e; intro p s t u e)
    rcases e with h | ⟨v,h,g⟩
    · exact .inl h
    · exact .inr ⟨_,v,h,g,Basket.adds_compl t⟩
  rcases step with ⟨v,h,g⟩ | ⟨w,v,h,g,j⟩
  · rw [a.adds g,a.twin h]; abel
  · have k : a.deficit (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Finset (Share (delta% ρ.2))) (fun ρ => Finset.univ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                            exact Transfer.doneClose _ _ q8))) = a.deficit t + a.deficit w :=
      a.adds (by (suffices q0 : ∀ {p : Stage} {t : Basket p} (w : Basket p), Basket.Adds t w Finset.univ → Basket.Adds t w Finset.univ from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                     let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q7
                     have q31 := fun (q23 : ShelfModel.Stage) => have q29 := (fun (q24 : ShelfModel.Sample → Stage) (q25 : Rep q23 p q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q24
                       (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.fits _ (fun ρ => Finset (Share ρ.2)) (fun ρ =>
                       Finset.univ) _ q8 _ q26 q27 :); (Transfer.doneBase q23 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Stage) q29 :)
                     have q33 := Transfer.doneClose _ _ q31
                     have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q40 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Basket (q2 (q4.run i)))
                       (q6 : Rep q4.stage t q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                       have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q9 :); have q39 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Basket (q2 (q4.run (q11.run i)))) (q13 : Rep q11.stage w q12) =>
                       have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                       have q15 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ t _ (fun i => q5 (q11.run i)) q14 (Rep.reidx q6 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ w _ q12 q15 q13 :);
                       have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Adds ρ.1.2 ρ.2 Finset.univ) _ _ q16 :); have q38 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample), Basket.Adds (q5 (q11.run (q18.run i))) (q12
                       (q18.run i)) Finset.univ) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
                       (Rep.reidx q3 q4) q11) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q8 _ t _ (fun i => q5 (q11.run (q18.run i))) q20 (Rep.reidx (Rep.reidx q6 q11) q18) :);
                       have q22 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.2) q8 _ w _ (fun i => q12 (q18.run i)) q21 (Rep.reidx q13 q18) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q20 :);
                       have q34 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.1.1.2) q8 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Finset (Share ρ.2)) (fun ρ => Finset.univ) q7 q8 q33) _ (fun i =>
                       Finset.univ) q22 q32 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2) _ _ q34 :); have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0 _ (q19 q36)) :);
                       (Transfer.doneBase q18.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ j _ q17 q38 :) :); (Transfer.discharge _ _ _ _ _ q10 q39 :) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q41 :); (Transfer.discharge _ _ _ _ _ q42 q40 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q43 :)
                     exact Transfer.doneClose _ _ q45); clear p a advance s t u e w v h g j; intro p t w j); exact j)
    rw [a.total_zero,a.twin h] at k
    rw [a.adds g]
    linarith

/-- Repeat basket advancement for an arithmetic progression of discrepancy. -/
private theorem deficit_zero (s : Baskets p) : a.deficit s = 0 := by
  obtain ⟨f,h⟩ : ∃ f : fixed ℕ ⟶ᵢ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)),
      (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) × (ℕ → Basket (delta% (delta% ρ.1).2))) (fun ρ => ∀ (i : ℕ), Basket.Advance (delta% (delta% ρ.1).2) ((delta% ρ.2) i) ((delta% ρ.2) (i + 1)))
         (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Basket (delta% ρ.2)) (fun ρ => ℕ → Basket (delta% (delta% ρ.1).2)) (Arr (fixed ℕ) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket
        (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) f)) := by
    (suffices q0 : ∀ {p : Stage} (s : Basket p), ∃ (f : ℕ → Basket p), ∀ (i : ℕ), Basket.Advance s (f i) (f (i + OfNat.ofNat (nat_lit 1))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
        let q12 := Arr (fixed ℕ) q7
        have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q25 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Basket (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type ℕ) :); have q9 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Basket (q2 (q4.run i))) q8 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage)
          (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q20 := (fun (q11 : NSA.Obj.El q12) (q13 : Reidx q4.stage) (q14 : (i : ShelfModel.Sample) → ℕ → Basket (q2
          (q4.run (q13.run i)))) (q15 : Rep q13.stage q11 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
          (Rep.reidx q3 q4) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q7 _ s _ (fun i => q5 (q13.run i)) q16 (Rep.reidx q6 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ → Basket ρ.1.2) q12 _ q11 _ q14 q17 q15 :); (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ℕ), Basket.Advance ρ.1.2 (ρ.2 i) (ρ.2 (i + 1))) _ _ q18 :) :); have q21 := (@Transfer.tr_ex q4.stage q12 (fun i => ℕ → Basket (q2
          (q4.run i))) (fun f => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × (ℕ → Basket ρ.1.2)) (fun ρ => ∀ (i : ℕ), Basket.Advance ρ.1.2 (ρ.2 i) (ρ.2 (i + 1))) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => ℕ → Basket ρ.1.2) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
          (fixed Stage) Transfer.Prog.empty p) s) f)) (fun i f => ∀ (i_1 : ℕ), Basket.Advance (q5 i) (f i_1) (f (i_1 + 1))) q10 q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 (q2 (q4.run q22)) (q5 q22) :);
          (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q21 q23) :) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q27 := (Transfer.Prog.rep_readType _
          (fun ρ => Basket ρ.2) _ _ q26 :); (Transfer.discharge _ _ _ _ _ q27 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q28 :)
        exact Transfer.doneClose _ _ q30); clear p a deficit_zero s; intro p s)
    choose g hg using Basket.exists_advance s
    exact ⟨fun i => g^[i] s, fun i => by dsimp only; rw [Function.iterate_succ_apply']; exact hg _⟩
  refine bounded_arith (fun i => a.deficit (f i)) ?_ (fun _ => a.bounded _) _ ?_
  · unfold deficit hubDim; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (legal_view a J) (Transfer.Prog.plot_read
      ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Scope ρ.1.2) (fun ρ => Basket.roof ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
      (fixed Stage) Transfer.Prog.empty p) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))))) (Plot.app (Plot.app (Scale.legal_res' J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => ℝ) (fun ρ =>
    Basket.density ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) (Plot.app
    (legal_ieval_const f J) ‹Plot x›)))) (plot_proof fun i => den_mod G (ieval f (x i))))
  · intro i; apply a.advance
    (suffices q0 : ∀ {p : Stage} (s : Basket p) (f : ℕ → Basket p), (∀ (i : ℕ), Basket.Advance s (f i) (f (i + 1))) → ∀ (i : ℕ), Basket.Advance s (f i) (f (i + 1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
        let q14 := Arr (fixed ℕ) q7
        let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s
        have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q46 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Basket (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type ℕ) :); have q9 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Basket (q2 (q4.run i))) q8 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage)
          (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q45 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → ℕ → Basket (q2 (q4.run (q11.run i))))
          (q13 : Rep q11.stage f q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q7 _ s _ (fun i => q5 (q11.run i)) q15 (Rep.reidx q6 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ → Basket ρ.1.2) q14 _ f _ q12 q16 q13 :);
          have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ℕ), Basket.Advance ρ.1.2 (ρ.2 i) (ρ.2 (i + 1))) _ _ q17 :); have q44 := (fun (q19 : Reidx q11.stage) (q20 : ∀ (i : ShelfModel.Sample) (i_1 : ℕ), Basket.Advance (q5 (q11.run
          (q19.run i))) (q12 (q19.run i) i_1) (q12 (q19.run i) (i_1 + 1))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q19.stage)
          (@Transfer.tr_std q19.stage Type ℕ) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Basket (q2 (q4.run (q11.run (q19.run i))))) q23 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q3 q4) q11) q19))) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q19.run i)) q24 (@Rep.reidx _ q14 _ f q12 q13 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run (q19.run i))))
          (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q19) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q7 _ s _ (fun i => q5 (q11.run (q19.run i))) q28 (Rep.reidx
          (Rep.reidx q6 q11) q19) :); have q42 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q19.stage i q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ i _ q21 q25 q22 :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q7 f i) _ q26 :); have q31 := (@Transfer.Prog.models_push q19.stage ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q7 q30 (ieval f i)
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩, q5 (q11.run (q19.run i))⟩) (fun i => q12 (q19.run i) (q21 i)) q29 q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q21
          (@Transfer.Prog.models_empty q19.stage) q22 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q32 (@Transfer.tr_std q19.stage ℕ 1) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat i 1) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ (i + 1) _ (fun i => q21 i + 1) q25 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (fixed ℕ) q7 f (i + 1)) _ q35 :); have q37 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) × Basket ρ.1.2) (fun ρ => Basket ρ.1.1.2) q7 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Stage) × Basket ρ.2) (fun ρ => Basket ρ.1.2) q7 q30 (ieval f i)) (ieval f (i + 1)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run i)))⟩, q5 (q11.run (q19.run i))⟩, q12 (q19.run i) (q21 i)⟩) (fun i =>
          q12 (q19.run i) (q21 i + 1)) q31 q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Basket.Advance ρ.1.1.2 ρ.1.2 ρ.2) _ _ q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 _ _ (q20 q39) (q21 q39) :);
          (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19.stage Type ℕ) q42 :) :); (Transfer.dischargeProof _ _ _ h _ q18 q44 :) :);
          (Transfer.discharge _ _ q14 _ _ q10 q45 :) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Basket ρ.2) _ _ q47 :); (Transfer.discharge _ _ _ _ _ q48 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q49 :)
        exact Transfer.doneClose _ _ q51); clear p a deficit_zero s f h i; intro p s f h i); exact h i

set_option maxHeartbeats 4000000 in
/-- Calibration: seat length equals stake (half share fraction) in residue field. -/
theorem size (M : Masks p) : (a.seats M).dim = G.res (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => stake (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask
  (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) M) (fixed ℝ) (by
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q10 := (fun (q4 : Reidx q1)
                                                            (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i))) (q6 : Rep q4.stage M q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                            (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType
                                                            ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ M _ q5 q7 q6 :);
                                                            have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :);
                                                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                            Mask ρ.2) _ _ q11 :); (Transfer.discharge _ _ _ _ _ q12 q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q13 :)
                                                          exact Transfer.doneClose _ _ q15))) := by
  have e : dens (p:=p) (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask (delta% ρ.2)) (fun ρ => Basket (delta% (delta% ρ.1).2)) (fun ρ => Basket.load (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask
    (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p) M) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i)))
                              (q6 : Rep q4.stage M q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                              have q8 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                              (fixed Stage) Transfer.Prog.empty p)) _ M _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Basket ρ.1.2) (fun ρ =>
                              Basket.load ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
                              (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _
                              (fun ρ => Mask ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                            exact Transfer.doneClose _ _ q16))) = (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => stake (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) M) (fixed ℝ) (by
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q10 := (fun (q4 : Reidx q1)
                                                                         (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i))) (q6 : Rep q4.stage M q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                                                                         (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2)
                                                                         (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                                         (fixed Stage) Transfer.Prog.empty p)) _ M _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _ (fixed ℝ) _ q8
                                                                         (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                                         (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q11 :); (Transfer.discharge _ _ _ _ _ q12 q10 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q13 :)
                                                                       exact Transfer.doneClose _ _ q15))) := by
    (suffices q0 : ∀ {p : Stage} (M : Mask p), Basket.density (Basket.load M) = stake M from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        let q16 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Basket ρ.2) q7
        let q17 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q7) q7 M
        have q33 := fun (q18 : ShelfModel.Stage) => have q31 := (fun (q19 : ShelfModel.Sample → Stage) (q20 : Rep q18 p q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q19
          (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q21 :); have q30 := (fun (q23 : Reidx q18) (q24 : (i : ShelfModel.Sample) → Mask (q19 (q23.run i)))
          (q25 : Rep q23.stage M q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q19 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q20 q23) :);
          have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
          Mask ρ.2) q7) _ M _ q24 q26 q25 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Basket ρ.1.2) (fun ρ => Basket.load ρ.2) _ q16 _ q28 q27 :); (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ _ _ _ q22 q30 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stage) q31 :)
        have q34 := Transfer.doneClose _ _ q33
        let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask ρ.2) (fun ρ => Basket ρ.1.2) (fun ρ => Basket.load ρ.2) q17 q16 q34
        have q42 := fun (q8 : ShelfModel.Stage) => have q40 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9
          (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Basket ρ.2) _ _ q11 :); have q39 := (fun (q13 : Reidx q8) (q14 : (i : ShelfModel.Sample) → Basket (q9 (q13.run i)))
          (q15 : Rep q13.stage q35 q14) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q10 q13) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Basket ρ.2) q16 _ q35 _ q14 q36 q15 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Basket.density ρ.2) _ (fixed ℝ) _ q37 (@Transfer.tr_std q13.stage Type ℝ) :);
          (Transfer.doneBase q13.stage _ q38 :) :); (Transfer.discharge _ _ _ _ _ q12 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q40 :)
        have q60 := fun (q46 : ShelfModel.Stage) => have q58 := (fun (q47 : ShelfModel.Sample → Stage) (q48 : Rep q46 p q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q47
          (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q49 :); have q57 := (fun (q51 : Reidx q46) (q52 : (i : ShelfModel.Sample) → Mask (q47 (q51.run i)))
          (q53 : Rep q51.stage M q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q47 (q51.run i)) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q48 q51) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q7) _ M _ q52 q54 q53 :); have q56 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _
          (fixed ℝ) _ q55 (@Transfer.tr_std q51.stage Type ℝ) :); (Transfer.doneBase q51.stage _ q56 :) :); (Transfer.discharge _ _ _ _ _ q50 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type Stage) q58 :)
        have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q65 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i))) (q6 : Rep q4.stage M q5) =>
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
          Basket ρ.2) q16 _ q35 _ (fun i => Basket.load (q5 i)) q43 (@Transfer.Prog.rep_read _ _ _ _ q17 q16 q34 _ (@Transfer.Prog.models_push _ _ _ _ q7 M _ q5 q43 q6)) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q42) _ q44 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ (@Transfer.Prog.models_push _ _ _ _ q7 M _ q5 q43 q6) :); have q63 := (fun (q62 : ShelfModel.Sample) => @q0 (q2
          (q4.run q62)) (q5 q62) :); have q64 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (dens q35) _ _ _ q45 q61) q63 :); (Transfer.doneBase q4.stage _ q64 :) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q66 :); (Transfer.discharge _ _ _ _ _ q67 q65 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q68 :)
        exact Transfer.doneClose _ _ q70); clear p a size M; intro p M); exact Basket.density_load _
  rw [←e,a.loaded]
  exact sub_eq_zero.mp (a.deficit_zero _)

theorem sized (M : Masks p) {d : ℝˢ} (e : (Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Mask (delta% ρ.2)) × ℝ) (fun ρ => stake (delta% (delta% ρ.1).2) = (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Mask (delta% ρ.2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) M) d))) :
    (a.seats M).dim = G.res d := by
  rw [a.size]
  congr 1; (suffices q0 : ∀ {p : Stage} (M : Mask p) {d : ℝ}, stake M = d → stake M = d from (by
               set_option backward.isDefEq.respectTransparency false in
               have q29 := fun (q15 : ShelfModel.Stage) => have q27 := (fun (q16 : ShelfModel.Sample → Stage) (q17 : Rep q15 p q16) => have q24 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → Mask (q16 (q18.run i)))
                 (q20 : Rep q18.stage M q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :);
                 have q22 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                 (fixed Stage) Transfer.Prog.empty p)) _ M _ q19 q21 q20 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _ (fixed ℝ) _ q22 (@Transfer.tr_std q18.stage Type ℝ) :);
                 (Transfer.doneBase q18.stage _ q23 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 Mask ρ.2) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stage) q27 :)
               have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q37 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i)))
                 (q6 : Rep q4.stage M q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                 (fixed Stage) Transfer.Prog.empty p)) _ M _ q5 q9 q6 :); have q35 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 q10 q8 :);
                 have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => stake ρ.1.2 = ρ.2) _ _ q11 :); have q34 := (fun (q13 : Reidx q4.stage) (q14 : ∀ (i : ShelfModel.Sample), stake (q5 (q13.run i)) = q7 (q13.run i)) =>
                 have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
                 (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q13)) (@Rep.reidx _ _ _ M q5 q6 q13)) :); have q31 := (Transfer.tr_eq _ _ _ _ _ _ q30 (Rep.reidx q8 q13) :); have q33 := (Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) =>
                 q0 _ (q14 q32)) :); (Transfer.doneBase q13.stage _ q33 :) :); (Transfer.dischargeProof _ _ _ e _ q12 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q35 :) :);
                 have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q38 :);
                 (Transfer.discharge _ _ _ _ _ q39 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q40 :)
               exact Transfer.doneClose _ _ q42); clear p a sized M d e; intro p M d e); exact e

end Console
end OAI.NumberTheory.EllipticRank.Geo
