-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.View

/-!
# A legal regularized volume unit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable (V) {g : Scale}

def volumeUnit := max V.dim (G.res G.v⁻¹)

theorem legal_volumeUnit : Legal (@volumeUnit G κ C) := by unfold volumeUnit; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_max J) (Plot.app (legal_dim J) a)) (legal_auto (Scale.res G (Scale.v G)⁻¹) J)

theorem volumeUnit_pos : 0 < V.volumeUnit := by unfold volumeUnit; (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := (Scale.v G)⁻¹
                                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                    let q6 := Tropic.Step.one q5
                                                                    have q9 := fun (q7 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                                    let q10 := q2 - Scale.R.val (Scale.res G q2)
                                                                    have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q12 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q6) (Tropic.fork q5 2 (fun h =>
                                                                                                       Tropic.Step.cost q5 (Scale.v G)) (Tropic.fork q5 3 (fun h => Scale.v G) fun h => q2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => 2)
                                                                      fun h => Tropic.Op.sub q5 2 (Scale.v G)) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max (Scale.R.val (dim V)) (Scale.R.val (Scale.res G q2))) (Scale.R.val
                                                                      (Scale.res G q2))) (Tropic.fork q5 8 (fun h => Scale.R.val (Scale.res G q2)) fun h => max (Scale.R.val (dim V)) (Scale.R.val (Scale.res G q2))))) }
                                                                    have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 1 q6 11 rfl rfl)
                                                                    have q14 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q13) 2
                                                                    have q15 := Tropic.spot_intro q5 q12 3 (Scale.v G) 11 rfl rfl
                                                                    have q17 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rscale q5 q12 _ _ (@Tropic.spot_intro q5 q12 5 _ 11 rfl rfl) q6 _
                                                                      (Tropic.spot_intro q5 q12 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 11 rfl rfl) _ _ q15 _ _
                                                                      (@Tropic.spot_intro q5 q12 5 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                    have q18 := Tropic.spot_intro q5 q12 6 (Tropic.Op.sub q5 2 (Scale.v G)) 11 rfl rfl
                                                                    have q19 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v G))) (Tropic.Op.leSub q5 2 (Scale.v G)) (Scale.two_le G)
                                                                    have q22 := fun (q16 : ¬Tropic.Promo q5 true q6 (Scale.v G)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q18 q19) :);
                                                                      (Tropic.Lin.finish q5 q12 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q12 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q20) 1 (@Tropic.checked q5 q12 _ 11 rfl rfl)
                                                                         (Tropic.Step.pos_one q5) :)
                                                                    have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
                                                                    let q24 := Tropic.Step.two q5
                                                                    have q25 := Tropic.Mag.ofInv _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q12 4 q2 11 rfl rfl) rfl (Tropic.Step.cmp_link _ q24 _ _ q23 q9)
                                                                    have q26 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q25)
                                                                    have q27 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q12 1 q6 11 rfl rfl) _ _ q15 q23 q9 (Tropic.Mag.twoMark q5 (Scale.v G))
                                                                    have q28 := Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27)
                                                                    have q30 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) q3 q9 _ q28 (@Tropic.checked q5 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :)
                                                                    have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q30)
                                                                    have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q10) (@Iff.refl _) q31
                                                                    have q34 := Tropic.spot_intro q5 q12 8 (Scale.R.val (Scale.res G q2)) 11 rfl rfl
                                                                    have q35 := Tropic.Op.subRow q5 q2 (Scale.R.val (Scale.res G q2))
                                                                    have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q10 11 rfl rfl) _ _ q34 _ _ (Tropic.spot_intro q5 q12 4 q2 11 rfl rfl) q35
                                                                    have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 7 _ 11 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q5 q12 8 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 9 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q36
                                                                    have q44 := Tropic.Op.maxY q5 (Scale.R.val (dim V)) (Scale.R.val (Scale.res G q2))
                                                                    have q45 := Tropic.Lin.ofGood _ _ true q2 false _ _ (@Tropic.spot_intro q5 q12 7 _ 11 rfl rfl) q44
                                                                    have q49 := fun (q47 : Tropic.Good q5 true true q2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q22) (@Iff.mp _ _
                                                                      (@Tropic.Step.inv_good q5 _ q2 rfl _ _) q47)
                                                                    have q55 := fun (q53 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_link _ q24 _ _ q23 q9 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ q2 rfl _ _) q53)
                                                                    have q56 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q13)
                                                                    have q57 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 (Scale.v G)) 11 rfl rfl
                                                                    have q58 := Tropic.Mag.marked _ _ _ _ _ q57 (Tropic.Mag.rootMark q5 (Scale.v G))
                                                                    have q60 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 11 4)))))))) 11 rfl rfl
                                                                    have q62 := fun (q1 : ¬0 < max (dim V) (Scale.res G q2)) => have q40 := (fun (q38 : ¬Tropic.Good q5 true true (max (Scale.R.val (dim V)) (Scale.R.val (Scale.res G q2)))) =>
                                                                      q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ _) q38)) :); have q41 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _
                                                                      (@Tropic.spot_intro q5 q12 9 _ 11 rfl rfl) (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q37)
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q41 :); have q51 := (fun (q33 : ¬Tropic.Promo q5 true q2 q10) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                      (Tropic.spot_intro q5 q12 0 q10 11 rfl rfl) q33 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q45 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 11 0))) q43 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q12 4 q2 11 rfl rfl) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 8)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q46) 0 (@Tropic.checked q5 q12 _ 11 rfl rfl) q49 :) :);
                                                                      have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q58) _
                                                                      (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q24 _ _ q15 _ _ q57 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_link _ q24 _ _ q23 q9) (Tropic.Mag.twoMark q5
                                                                      (Scale.v G))) _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.ofUnit q5 q12 _ _ q25) _ (@Tropic.Mag.weak q5 q12 _ q24 q2 _ (Tropic.spot_intro q5 q12 4 q2 11 rfl rfl) q10 _
                                                                      (Tropic.spot_intro q5 q12 0 q10 11 rfl rfl) q52 q55 (Tropic.Mag.twoMark q5 (Scale.v G))))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q5 q12 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 11 rfl rfl) q32 (Tropic.Step.cmp_link _ q24 _ _ q52 q55) _ q59 q60 :);
                                                                      (Tropic.Mag.finish _ _ q61 :)
                                                                    exact Classical.byContradiction q62)

theorem dim_le_volumeUnit : V.dim ≤ V.volumeUnit := le_max_left ..

theorem volumeUnit_eq (h : G.res G.v⁻¹ ≤ V.dim) : V.volumeUnit = V.dim :=
  max_eq_left h

abbrev volView (g : Scale) (l : g ≤ G) : C.View g :=
  ⟨V,V.volumeUnit,V.volumeUnit_pos,by
    have n : 0 ≤ V.dim / V.volumeUnit := div_nonneg V.dim_nonneg V.volumeUnit_pos.le
    have u := (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     have q5 := Tropic.Op.divRow q4 (Scale.R.val (dim V)) (Scale.R.val (volumeUnit V))
     let q6 := Scale.R.val (dim V) / Scale.R.val (volumeUnit V)
     let q8 := Tropic.Step.one q4
     have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 q8) }) 2 (Tropic.Op.sub q4 q6 q8) 7 rfl rfl
     have q13 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (dim V / volumeUnit V)) (@Scale.R.val G 1)) (Tropic.Good q4 true true (Tropic.Op.sub q4 q6 q8)) (Tropic.Op.leSub q4 q6 q8) (@Iff.mp _ _ (@RTrop.le G _ _) u)
     have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 q8) }) 0 q8 7 rfl rfl
     have q18 := @Iff.mp _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 (dim V / volumeUnit V)) n
     have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 q8) }) 1 q6 7 rfl rfl
     have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 q8) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q27 := fun (q1 : ¬Scale.Mod g (Scale.R.val (dim V / volumeUnit V))) => have q9 := (fun (q2 : Tropic.Good q4 false false (Scale.R.val (dim V))) => have q7 := (Tropic.Step.prod_left q4 (Scale.R.val (dim V)) (Tropic.Op.inv q4
       (Scale.R.val (volumeUnit V))) q6 q5 q2 :); (Tropic.Step.cmp_z q4 (Scale.v g) q6 q8 q1 q7 :) :); have q10 := (Tropic.Step.cmp_link q4 (Scale.v G) (Scale.R.val (dim V)) q8 (@Scale.R.mod G (dim V)) q9 :); have q20 := (fun
       (q17 : Tropic.Good q4 true true q6) => Tropic.Step.cmp_z q4 (Scale.v g) q6 q8 q1 (Tropic.Step.sign_zero _ _ q18 q17) :); have q22 := (fun (q11 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q8) => have q15 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q12 q13) :);
       have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q6 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q8 _ (@Tropic.spot_intro q4 _ 0 q8 7 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 1 q6 7 rfl rfl)
       (@Tropic.Op.subRow q4 q6 q8))) _ q15 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 q8) }) true q6 true (Tropic.Pack.spot (Nat.pow 7 1))
       (@Tropic.spot_intro q4 _ 1 q6 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q14
       (Classical.byContradiction q22) (Tropic.Step.cmp_z q4 (Scale.v g) q6 q8 q1) (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q23 q1 q10 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
     exact Classical.byContradiction q27),l⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_volView : Legal (fun V : C.Obj => V.volView g) := by unfold volView; (set_option backward.isDefEq.respectTransparency false in
                                                                                             have q21 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                             let q22 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q21 }
                                                                                             let q25 := Tropic.Step.one q22
                                                                                             let q30 := Tropic.Step.two q22
                                                                                             have q31 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ (@Scale.instIsStrictOrderedRingR G)
                                                                                             have q32 := @PosMulReflectLE.toPosMulReflectLT _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ q31)
                                                                                             let q37 := fun (h : ℕ) => q25
                                                                                             have q61 := @volumeUnit_pos G κ C
                                                                                             have q94 : (∀ (q62 : HX.Obj C) (q63 : Scale), Scale.Mod q63 (Scale.R.val (dim q62 / volumeUnit q62))) := fun (q62 : HX.Obj C) (q63 : Scale) =>
                                                                                               let q65 := (volumeUnit q62 :); have q67 := (Tropic.Op.divRow q22 (Scale.R.val (dim q62)) (Scale.R.val q65) :); let q68 := (Scale.R.val
                                                                                               (dim q62) / Scale.R.val q65 :); have q74 := (@div_le_one _ _ _ q32 (dim q62) _ (@volumeUnit_pos G κ C q62) :); have q75 := (Iff.mp (@RTrop.le G
                                                                                               (dim q62 / q65) 1) (Iff.mpr q74 (@dim_le_volumeUnit G κ C q62)) :); let q76 := (Tropic.Op.sub q22 q68 q25 :); have q77 := (@Iff.mp (@LE.le
                                                                                               (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (dim q62 / q65)) (@Scale.R.val G 1)) (Tropic.Good q22 true true q76) (Tropic.Op.leSub q22 q68 q25) q75 :);
                                                                                               have q78 := (Tropic.spot_intro q22 ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q68) fun h =>
                                                                                               q76) }) 2 q76 7 rfl rfl :); have q79 := (Tropic.spot_intro q22 ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q68)
                                                                                               fun h => q76) }) 0 q25 7 rfl rfl :); have q83 := (@div_nonneg _ _ _ q32 _ _ (@dim_nonneg G κ C q62) (LT.lt.le (@volumeUnit_pos G κ C q62)) :);
                                                                                               have q84 := (@Iff.mp _ (Tropic.Good q22 true false q68) (@RTrop.le G 0 (dim q62 / q65)) q83 :); have q89 := (Tropic.spot_intro q22
                                                                                               ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q68) fun h => q76) }) 1 q68 7 rfl rfl :); have q91 := (Tropic.checked q22
                                                                                               ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q68) fun h => q76) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl :); have q93 := (fun (q64 : ¬Scale.Mod q63 (Scale.R.val (dim q62 / q65))) =>
                                                                                               have q71 := (fun (q66 : Tropic.Good q22 false false (Scale.R.val (dim q62))) => have q69 := (Tropic.Step.prod_left q22 (Scale.R.val (dim q62))
                                                                                               (Tropic.Op.inv q22 (Scale.R.val q65)) q68 q67 q66 :); (Tropic.Step.cmp_z q22 (Scale.v q63) q68 q25 q64 q69 :) :);
                                                                                               have q72 := (Tropic.Step.cmp_link q22 (Scale.v G) (Scale.R.val (dim q62)) q25 (@Scale.R.mod G (dim q62)) q71 :); have q86 := (fun
                                                                                               (q82 : Tropic.Good q22 true true q68) => Tropic.Step.cmp_z q22 (Scale.v q63) q68 q25 q64 (Tropic.Step.sign_zero _ _ q84 q82) :); have q88 := (fun
                                                                                               (q73 : ¬Tropic.Cmp q22 q30 q68 q25) => have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q79 q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                               (Tropic.Lin.ofGood _ _ _ q68 _ _ _ q78 q77) :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q22 _ _ q68 _
                                                                                               (@Tropic.Lin.radd q22 _ _ _ (@Tropic.spot_intro q22 _ 2 _ 7 rfl rfl) q25 _ (@Tropic.spot_intro q22 _ 0 q25 7 rfl rfl) q68 _
                                                                                               (@Tropic.spot_intro q22 _ 1 q68 7 rfl rfl) (@Tropic.Op.subRow q22 q68 q25))) _ q80 :); (Tropic.Lin.finish q22
                                                                                               ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q68) fun h => q76) }) true q68 true (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                               (@Tropic.spot_intro q22 _ 1 q68 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                                                               (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q81 0 (@Tropic.checked q22 _ _ 7 rfl rfl) q86 :) :);
                                                                                               have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q89 _ _ q79 (Classical.byContradiction q88) (Tropic.Step.cmp_z q22 (Scale.v q63) q68 q25 q64)
                                                                                               (Tropic.Mag.twoMark q22 (Scale.v q63)) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ q79 _ _ q89 q64 q72 _ q90 q91 :);
                                                                                               (Tropic.Mag.finish _ _ q92 :) :); (Classical.byContradiction q93 :)
                                                                                             exact fun (q1 : Probe) => have q96 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                               have q60 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : NSA.Obj.El q6.obj), g ≤ G) (q9 : Plot q8) =>
                                                                                               have q10 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :); have q11 := (Plot.app (@Chart.legal_mk G g κ C q6) (Plot.app
                                                                                               (Plot.asLegal q5 q6) q10) :); have q12 := (Plot.app (@legal_volumeUnit G κ C q6) (Plot.app (Plot.asLegal q5 q6) q10) :); have q14 := (fun
                                                                                               (q13 : NSA.Obj.El q6.obj) => @volumeUnit_pos G κ C (q4 (ieval q7 q13)) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q11 q12) q14
                                                                                               (@plot_proof q6 _ q14) :); have q55 : (∀ (q16 : NSA.Obj.El q6.obj), Scale.Mod g (Scale.R.val (dim (q4 (ieval q7 q16)) / volumeUnit (q4
                                                                                                                            (ieval q7 q16))))) := (fun (q16 : NSA.Obj.El q6.obj) => let q18 := (dim (q4 (ieval q7 q16)) :);
                                                                                               let q19 := (volumeUnit (q4 (ieval q7 q16)) :); let q23 := (Scale.R.val q18 :); let q24 := (q23 / Scale.R.val q19 :);
                                                                                               have q33 := (@div_le_one _ _ _ q32 q18 _ (@volumeUnit_pos G κ C (q4 (ieval q7 q16))) :); have q34 := (Iff.mpr q33 (@dim_le_volumeUnit G κ C (q4
                                                                                               (ieval q7 q16))) :); let q35 := (Tropic.Op.sub q22 q24 q25 :); have q36 := (@Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q18 / q19))
                                                                                               (@Scale.R.val G 1)) (Tropic.Good q22 true true q35) (Tropic.Op.leSub q22 q24 q25) (Iff.mp (@RTrop.le G _ _) q34) :);
                                                                                               have q38 := (Tropic.spot_intro q22 ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q24) fun h =>
                                                                                               q35) }) 2 q35 7 rfl rfl :); have q39 := (Tropic.spot_intro q22 ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q24)
                                                                                               fun h => q35) }) 0 q25 7 rfl rfl :); have q43 := (LT.lt.le (@volumeUnit_pos G κ C (q4 (ieval q7 q16))) :); have q44 := (@div_nonneg _ _ _ q32 _ _
                                                                                               (@dim_nonneg G κ C (q4 (ieval q7 q16))) q43 :); have q45 := (@Iff.mp _ (Tropic.Good q22 true false q24) (@RTrop.le G _ _) q44 :);
                                                                                               have q50 := (Tropic.spot_intro q22 ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q24) fun h =>
                                                                                               q35) }) 1 q24 7 rfl rfl :); have q52 := (Tropic.checked q22 ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q24) fun h =>
                                                                                               q35) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl :); have q54 := (fun
                                                                                               (q17 : ¬Scale.Mod g (Scale.R.val (q18 / q19))) => have q27 := (fun (q20 : Tropic.Good q22 false false q23) => Tropic.Step.cmp_z q22
                                                                                               (Scale.v g) q24 q25 q17 (@Tropic.Step.prod_left q22 q23 _ _ (@Tropic.Op.divRow q22 q23 _) q20) :); have q28 := (Tropic.Step.cmp_link q22
                                                                                               (Scale.v G) q23 q25 (@Scale.R.mod G q18) q27 :); have q47 := (fun (q42 : Tropic.Good q22 true true q24) => Tropic.Step.cmp_z q22
                                                                                               (Scale.v g) q24 q25 q17 (Tropic.Step.sign_zero _ _ q45 q42) :); have q49 := (fun (q29 : ¬Tropic.Cmp q22 q30 q24 q25) =>
                                                                                               have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q39 q29)
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q38 q36) :); have q41 := (Tropic.Lin.plus _ _ _ _ _
                                                                                               (@Tropic.Lin.ofZero q22 _ _ q24 _ (@Tropic.Lin.radd q22 _ _ _ (@Tropic.spot_intro q22 _ 2 _ 7 rfl rfl) q25 _
                                                                                               (@Tropic.spot_intro q22 _ 0 q25 7 rfl rfl) q24 _ (@Tropic.spot_intro q22 _ 1 q24 7 rfl rfl) (@Tropic.Op.subRow q22 q24 q25))) _ q40 :);
                                                                                               (Tropic.Lin.finish q22 ({ base := 7, env := Tropic.fork q22 0 q37 (Tropic.fork q22 1 (fun h => q24) fun h => q35) }) true q24 true
                                                                                               (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q22 _ 1 q24 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q41 0
                                                                                               (@Tropic.checked q22 _ _ 7 rfl rfl) q47 :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ q39 (Classical.byContradiction q49)
                                                                                               (Tropic.Step.cmp_z q22 (Scale.v g) q24 q25 q17) (Tropic.Mag.twoMark q22 (Scale.v g)) :);
                                                                                               have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q50 q17 q28 _ q51 q52 :); (Tropic.Mag.finish _ _ q53 :) :);
                                                                                               (Classical.byContradiction q54 :) :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q15 q55 (@plot_proof q6 _ q55) :); have q58 := (plot_proof (fun
                                                                                               (q57 : NSA.Obj.El q6.obj) => q8 q57) :); (@Plot.app _ _ _ _ _ _ _ _ q56 (fun (q57 : NSA.Obj.El q6.obj) => q8 q57) q58 :) :); (@plot_fun q2
                                                                                               (fun i => g ≤ G) (fun i x => Chart C g) (trivialSpace Unit) ((views C g).objSpace) (fun i => instLawTrivialSpaceUnit (g ≤ G)) (fun i x =>
                                                                                               Chart.instLawSpace) (fun i l => { carrier := q4 i, unit := volumeUnit (q4 i), pos := q61 (q4 i), bounded := q94 (q4 i) g, le := l }) q60 :) :);
                                                                                               (@plot_fun q1 (fun i => HX.Obj C) (fun i x => g ≤ G → Chart C g) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                                  (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom (trivialSpace Unit) (views C g).objSpace) (fun i =>
                                                                                                  instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i V l =>
                                                                                                  { carrier := V, unit := volumeUnit V, pos := q61 V, bounded := q94 V g, le := l }) q96 :))

theorem mass_volView (l : g ≤ G) (h : V.volumeUnit = V.dim) :
    (V.volView g l).mass = 1 := by
  rw [Arena.Obj.mass_eq,Chart.read,Chart.rel]
  change g.res (V.dim / V.volumeUnit).val = 1
  rw [← h,div_self V.volumeUnit_pos.ne']; (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := @Scale.R.val g (@Scale.res g (@Scale.R.val G 1))
                                           let q5 := Tropic.Step.one q3
                                           let q6 := Tropic.Op.sub q3 q4 q5
                                           have q7 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 9) (@Tropic.fork q3 (nat_lit 1) (Tropic.fork q3 0 (fun h => q6) fun h => q5) (@Tropic.fork q3 (nat_lit 2) (fun h => q4) (fun
                                             (x13 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4)))) 0 q6 9 rfl rfl
                                           have q8 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 9) (@Tropic.fork q3 (nat_lit 1) (Tropic.fork q3 0 (fun h => q6) fun h => q5) (@Tropic.fork q3 (nat_lit 2) (fun h => q4) (fun
                                             (x13 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4)))) 1 q5 9 rfl rfl
                                           have q9 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 9) (@Tropic.fork q3 (nat_lit 1) (Tropic.fork q3 0 (fun h => q6) fun h => q5) (@Tropic.fork q3 (nat_lit 2) (fun h => q4) (fun
                                             (x13 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4)))) 2 q4 9 rfl rfl
                                           have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q3 q4 q5)
                                           have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) q4 _ q9 q5 _ q8 (@Tropic.Op.subRow q3 q5 q4))
                                           have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                           have q18 := @Scale.R.gap g (@Scale.res g (@Scale.R.val G 1)) 1
                                           have q24 := Iff.refl (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v g) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4)))
                                           have q25 := Tropic.Op.impApp _ _ (@Scale.res_approx g (@Scale.R.val G 1)) (@Scale.R.mod g 1)
                                           have q26 := @Iff.mp _ (@Not (@Tropic.Cmp q3 (Scale.v g) q5 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4))) q24 q25
                                           have q29 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 9) (@Tropic.fork q3 (nat_lit 1) (Tropic.fork q3 0 (fun h => q6) fun h => q5) (@Tropic.fork q3 (nat_lit 2) (fun h => q4) (fun
                                             (x13 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4)))) 3 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                             (fixed ℝ)) _ (@Scale.R.val G 1) q4) 9 rfl rfl
                                           have q30 := Tropic.checked q3 (@Tropic.Basis.mk q3 (nat_lit 9) (@Tropic.fork q3 (nat_lit 1) (Tropic.fork q3 0 (fun h => q6) fun h => q5) (@Tropic.fork q3 (nat_lit 2) (fun h => q4) (fun (x13 : ℕ) =>
                                             @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))) 9 rfl rfl
                                           have q35 := fun (q1 : @Not (@Eq (Scale.R g) (@Scale.res g (@Scale.R.val G 1)) 1)) => have q16 := (fun (q14 : Tropic.Good q3 false false q6) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) (@Iff.mpr _ _
                                             (@Tropic.Op.eqSub q3 q4 q5) q14)) :); have q20 := (fun (q19 : @Eq (NSA.Obj.El (fixed ℝ)) q4 (@Scale.R.val g 1)) => q1 (@Iff.mpr _ _ (@RTrop.eq g _ _) q19) :);
                                             have q21 := (Tropic.Op.impApp _ _ q18 (Iff.mpr (@Iff.refl _) q20) :); have q23 := (fun (q17 : ¬Tropic.Cmp q3 (Scale.v g) q5 q6) => @Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _
                                             (Scale.v g) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q4 (@Scale.R.val g 1))))) (@Iff.refl _) q21 (@Iff.mpr _ _ (@Iff.refl _) q17) :);
                                             have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q32 := (fun (q13 : @Tropic.Cmp q3
                                             (Tropic.Step.two q3) q6 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4)) => have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
                                             (@Tropic.Mag.weak q3 _ _ _ q6 _ q7 _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) q13 q16 (@Tropic.Mag.twoMark q3 _)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q8 q26
                                             (Tropic.Step.cmp_link _ _ _ _ q13 q16) _ q28 q30 :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q12) (Tropic.Pack.spot
                                             (Nat.pow 9 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q29 q32) :); (Tropic.Lin.finish q3 (@Tropic.Basis.mk q3 (nat_lit 9) (@Tropic.fork q3 (nat_lit 1) (Tropic.fork q3 0 (fun h => q6) fun h =>
                                                                                                                      q5) (@Tropic.fork q3 (nat_lit 2) (fun h => q4) (fun (x13 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                                                                                                                      (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) q4)))) false q6 true (Tropic.Pack.spot (Nat.pow 9 0))
                                                                                                                      (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                      (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot
                                                                                                                      (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q33 0
                                                                                                                      (@Tropic.checked q3 _ _ 9 rfl rfl) q16 :)
                                           exact Classical.byContradiction q35)

end OAI.NumberTheory.RankCircuits.HX.Obj
