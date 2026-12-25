-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.ShowPair
public import OAI.NumberTheory.RankCircuits.Flags.AE
public import OAI.NumberTheory.RankCircuits.Flags.Arena

/-!
# Joint law on points

Pass any fine frame to a coarse joint law via an internal measure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj Tally HMeasure Filter
variable (V : C.Chart g) {X Y : V.carrier.Flag} (F : V.carrier.Frame)

structure Receipt where
  μ : HMeasure F.index
  [finite : g.ModMass μ]
  total {f : F.index → ℝˢ} (l : Legal f) (m : ∀ i, g.Mod (f i)) :
    V.read (Scale.sum (fun i => G.res (f i) * F.mass i)) = reval μ (fun i => g.res (f i))

attribute [instance] Receipt.finite

private theorem weight_exists :
    ∃ w : F.index ⟶ᵢ ℝˢ, (∀ i, 0 ≤ w i) ∧
      ∀ i, w i =ₐ[G.v] (V.rel (F.mass i)).val := by
  obtain ⟨w,h⟩ := (show Legal (fun i => V.rel (F.mass i)) by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_rel J) (legal_auto V J)) (Plot.app (Frame.legal_mass F J) ‹Plot x›)).approxRes
  obtain ⟨b,e⟩ := (show Legal (fun i => max (w i) 0) by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const w J) ‹Plot x›)) (legal_auto 0 J))).internal
  refine ⟨b,fun i => ?_,fun i => ?_⟩
  · rw [← congrFun e i]; exact le_max_right ..
  rw [← congrFun e i]; (set_option backward.isDefEq.respectTransparency false in
                        let q2 := ieval w i
                        let q3 := max q2 0
                        let q4 := Scale.R.val (rel V (Frame.mass F i))
                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                        let q7 := Tropic.Step.one q6
                        let q8 := q2 - q4
                        have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q8) (@Iff.refl _) (h i)
                        let q11 := Tropic.Step.two q6
                        let q12 := q3 - q4
                        let q13 := Scale.R.val V.unit
                        let q14 := Scale.R.val (Frame.mass F i) / q13
                        let q15 := Tropic.Op.sub q6 q3 q2
                        let q16 := Tropic.Step.zero q6
                        let q17 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q7) (Tropic.fork q6 2 (fun h => q12) fun h => q15)) (Tropic.fork q6 5 (Tropic.fork q6 4
                          (fun h => q2) fun h => q3) (Tropic.fork q6 6 (fun h => q14) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q3 q16) fun h => q16))) }
                        have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q3 15 rfl rfl) (Tropic.Op.subRow q6 q3 q14)
                        have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q2 15 rfl rfl) (Tropic.Op.subRow q6 q2 q14)
                        have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
                        have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 4 q2 15 rfl rfl) q3 _
                          (@Tropic.spot_intro q6 _ 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q2))) _ q20
                        have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 3 q15 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 4 q2 15 rfl rfl) q3 _
                          (Tropic.spot_intro q6 q17 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q2))) _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 7 _ 15 rfl rfl) q16 _
                          (@Tropic.spot_intro q6 q17 8 q16 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q17 5 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q16)) _ (Tropic.Lin.rzNeg _ _ _ q19))
                        have q25 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q16)
                        have q26 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q17 8 q16 15 rfl rfl) q25
                        have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q26
                        let q31 := Tropic.Op.inv q6 q13
                        have q35 := fun (q30 : Tropic.Good q6 false false q13) => have q32 := (Iff.mpr (Tropic.Step.inv_good q6 q13 q31 rfl false false) q30 :); have q33 := (Iff.mp (Tropic.Step.inv_good q6 q13 q31 rfl true true)
                          (Tropic.Step.of_zero _ _ true q32) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q16 q13) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                                    (@pos G κ C g V)) q33 :)
                        have q36 := Tropic.Step.cmp_link q6 (Scale.v G) q13 q7 (@Scale.R.mod G V.unit) q35
                        have q41 := Tropic.Op.divRow q6 (Scale.R.val (Frame.mass F i)) q13
                        have q44 := fun (q42 : ¬Tropic.Good q6 true false q31) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q16 q13) (Iff.mp (@RTrop.lt G 0 V.unit)
                          (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q13 q31 rfl true true) (@Tropic.Step.sign_cover q6 q31 q42))
                        have q45 := Tropic.Step.prod_sign q6 (Scale.R.val (Frame.mass F i)) q31 q14 q41 false false (@Iff.mp _ _ (@RTrop.le G _ _) (@Frame.mass_nonneg G κ C _ F i)) (Classical.byContradiction q44)
                        have q46 := Tropic.Lin.ofGood _ _ _ q15 false _ _ (Tropic.spot_intro q6 q17 6 q14 15 rfl rfl) q45
                        have q69 := fun (q1 : ¬AlmostEq (Scale.v G) q3 q4) => have q29 := (fun (q28 : ¬Tropic.Cmp q6 (Scale.v G) q7 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                          (Classical.byContradiction q29) q36 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q12 15 rfl rfl) (Classical.byContradiction q29) q36
                          (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q60 := (fun (q22 : Tropic.Cmp q6 q11 q12 q15) => have q38 := (Tropic.Op.maxComp q6 q2 q16 (Tropic.Step.cmp_link _ _ _ _ q22 q37) :); have q39 := (Tropic.Step.of_zero _
                          (Tropic.Op.sub q6 q3 q16) true q38 :); have q40 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q17 7 _ 15 rfl rfl) q39 :); have q52 := (fun (q50 : Tropic.Good q6 true true q15) =>
                          have q51 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q6 q2 q16) q50 :); (Tropic.Step.cmp_link _ _ _ _ q22 q37 q51 :) :); have q54 := (fun (q23 : ¬Tropic.Promo q6 false q15 q8) =>
                          have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 15 rfl rfl) q23 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q46 (Tropic.Pack.spot (Nat.pow 15 0)) q47 :);
                          have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q40 _ q48 :); (Tropic.Lin.finish q6 q17 true q15 true (Tropic.Pack.spot (Nat.pow 15 3))
                          (Tropic.spot_intro q6 q17 3 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                          (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 15 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                          (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q49) 0 (@Tropic.checked q6 q17 _ 15 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :);
                          have q56 := (Tropic.Step.cmp_link _ q11 _ _ q55 (Tropic.Step.cmp_link _ _ _ _ q22 q37) :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q6 q17 _ _ (@Tropic.Mag.weak q6 q17 _ q11 q12 _
                          (Tropic.spot_intro q6 q17 2 q12 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 3 q15 15 rfl rfl) q22 q37 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q17 _ q11 q15 _
                          (Tropic.spot_intro q6 q17 3 q15 15 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 0 q8 15 rfl rfl) q55 (Tropic.Step.cmp_link _ _ _ _ q22 q37) (@Tropic.Mag.twoMark q6 _))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (Tropic.spot_intro q6 q17 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 15 rfl rfl) q9 q56 _ q58 (@Tropic.checked q6 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :);
                          have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 3 q15 15 rfl rfl) q60 :); have q66 := (fun (q10 : ¬Tropic.Cmp q6 q11 q12 q8) => have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                          (Tropic.spot_intro q6 q17 0 q8 15 rfl rfl) q10 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q61 (Tropic.Pack.spot (Nat.pow 15 0)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ false q12 _ q21) _ q63 :); (Tropic.Lin.finish q6 q17 false q12 false (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q6 _ 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0)))) q64 0
                          (@Tropic.checked q6 q17 _ 15 rfl rfl) q37 :) :); have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q37 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q9 q67 _ (@Tropic.Mag.plus q6 q17 _ _ q57 _ (@Tropic.Mag.weak q6 q17 _ q11 q12 _ (Tropic.spot_intro q6 q17 2 q12 15 rfl rfl) q8 _
                          (Tropic.spot_intro q6 q17 0 q8 15 rfl rfl) (Classical.byContradiction q66) q37 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
                        exact Classical.byContradiction q69)

private theorem mean_approx [HFinite F.index] (w : F.index ⟶ᵢ ℝˢ)
    (h : ∀ i, w i =ₐ[G.v] (V.rel (F.mass i)).val)
    {f : F.index → ℝˢ} (l : Legal f) (m : ∀ i, g.Mod (f i)) :
    hsum (fun i => w i * f i) =ₐ[G.v]
      (V.rel (Scale.sum (fun i => G.res (f i) * F.mass i))).val := by
  have e : V.rel (Scale.sum (fun i => G.res (f i) * F.mass i)) =
      Scale.sum (fun i => V.rel (F.mass i) * G.res (f i)) := by
    have lf : Legal (fun i => G.res (f i)) := Scale.legal_res_of_mod l (fun i => V.up (m i))
    unfold rel; (suffices q0 : ∀ (i : NSA.Obj.El F.index), Scale.res G (f i) * Frame.mass F i / V.unit = Frame.mass F i / V.unit * Scale.res G (f i) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q3 := F.index
                    have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (lf q1) q4) :); have q6 := (Plot.app
                      (@Frame.legal_mass G κ C V.carrier F q1) q4 :); (Plot.app q5 q6 :)
                    have q8 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.res G
                      (f i) * Frame.mass F i) q7
                    have q9 := @Frame.small G κ C V.carrier F
                    have q10 := @Scale.small_hFinite _ _ q9
                    let q11 := HFinset.univ q3
                    have q12 := @testable_sub _ (HFinset.pred q11) (@Scale.Small.testable _ _ q9)
                    have q13 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q12
                    have q14 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q9)
                    have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (count q11)) (fun i => Scale.res G (f i) * Frame.mass F i) q8
                    have q22 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El q3) (q18 : Plot q17) => have q19 := (Plot.app (@Frame.legal_mass G κ C V.carrier F q16) q18 :); have q20 := (Plot.app
                      (@Scale.legal_div_const G V.unit q16) q19 :); (Plot.app (Plot.app (@Scale.legal_mul G q16) q20) (Plot.app (lf q16) q18) :)
                    have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                      Frame.mass F i / V.unit * Scale.res G (f i)) q22
                    have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (count q11)) (fun i => Frame.mass F i / V.unit * Scale.res G (f i)) q23
                    have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportCount q3 q11)
                    have q26 := @Scale.instIsStrictOrderedRingR G
                    exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.div _ V.unit q15) q24 True.intro q0)); intro; ring
  rw [e]
  refine Scale.sum_approx (I := F.index) (G := G)
    (g := fun i => w i * f i) (f := fun i => V.rel (F.mass i) * G.res (f i)) (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const w J) ‹Plot x›)) (Plot.app (l J) ‹Plot x›))) ?_
  intro i
  rw [Scale.R.val_mul]
  exact (h i).mul (Scale.res_approx (V.up (m i))) (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := ieval w i
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Scale.R.val V.unit
                                                       let q7 := Tropic.Op.inv q5 q6
                                                       have q11 := fun (q3 : Tropic.Good q5 false false q6) => have q8 := (Iff.mpr (Tropic.Step.inv_good q5 q6 q7 rfl false false) q3 :); have q9 := (Iff.mp
                                                         (Tropic.Step.inv_good q5 q6 q7 rfl true true) (Tropic.Step.of_zero _ _ true q8) :);
                                                         (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                            (@pos G κ C g V)) q9 :)
                                                       let q12 := Tropic.Step.one q5
                                                       have q13 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q12 (@Scale.R.mod G V.unit) q11
                                                       let q14 := q2 - Scale.R.val (rel V (Frame.mass F i))
                                                       have q15 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q12 q14) (@Iff.refl _) (h i)
                                                       let q17 := Tropic.Step.two q5
                                                       let q18 := Scale.R.val (Frame.mass F i) / q6
                                                       let q19 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q2) (Tropic.fork q5 2 (fun h => q14) fun h => q18) }
                                                       have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q19 2 q14 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q18 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl)
                                                         (Tropic.Op.subRow q5 q2 q18)
                                                       have q21 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q20)
                                                       have q37 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                       have q39 := fun (q1 : ¬Grow (Scale.v G) q2 1) => have q28 := (fun (q22 : Tropic.Cmp q5 q17 q2 q18) => have q23 := (Tropic.Step.cmp_link _ _ _ _ q22 (Tropic.Step.cmp_z q5
                                                         (Scale.v G) q2 q12 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q18 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q12 7 rfl rfl) (@Scale.R.mod G
                                                         (Frame.mass F i / V.unit)) q23 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl) _ _
                                                         (Tropic.spot_intro q5 q19 3 q18 7 rfl rfl) q22 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q12 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.plus q5 q19 (Scale.v G)
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) q24 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 7 1)))) q25 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q12 7 rfl rfl) _ _
                                                         (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl) q1 q13 _ q26 (@Tropic.checked q5 q19 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                         (Tropic.spot_intro q5 q19 3 q18 7 rfl rfl) q28 :); have q33 := (fun (q16 : ¬Tropic.Cmp q5 q17 q2 q14) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                         (Tropic.spot_intro q5 q19 2 q14 7 rfl rfl) q16 :); have q31 := (Tropic.Lin.plus q5 q19 false q2 (Tropic.Pack.spot (Nat.pow 7 3)) q29 (Tropic.Pack.spot (Nat.pow 7 2)) q30 :);
                                                         (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q21 _ q31) 0 (@Tropic.checked q5 q19 _ 7 rfl rfl) (Tropic.Step.cmp_z q5
                                                         (Scale.v G) q2 q12 q1) :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q12 q1) :);
                                                         have q35 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q19 2 q14 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q12 7 rfl rfl) q15 q34 :);
                                                         have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q14 7 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z q5
                                                         (Scale.v G) q2 q12 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q12 7 rfl rfl) _ _
                                                         (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
                                                       exact Classical.byContradiction q39)) (V.up (m i))

instance : Nonempty (Receipt V F) := by
  obtain ⟨w,n,h⟩ := weight_exists V F
  have := G.small_hFinite F.index
  let μ := density (count (HFinset.univ F.index)) w (fun i _ => n i)
  have k {f : F.index → ℝˢ} (l : Legal f) (m : ∀ i, g.Mod (f i)) :
      heval μ f =ₐ[G.v] (V.rel (Scale.sum (fun i => G.res (f i) * F.mass i))).val := by
    have e : heval μ f = hsum (fun i => w i * f i) := by
      obtain ⟨f,rfl⟩ := l.internal
      (suffices q0 : ∀ (capture : Type) (capture_1 : Finite capture) (w : capture → Real) (this : Finite capture) (capture_2 : ∀ (i : capture), @Membership.mem capture (Finset capture) (@SetLike.instMembership (Finset capture) capture
         (@Finset.instSetLike capture)) (@FMeasure.supp capture (@FMeasure.count capture (@Finset.univ capture (@Fintype.ofFinite capture (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit capture) this)))))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0)
         (@Zero.toOfNat0 Real Real.instZero)) (w i)) (f : capture → Real), @Eq Real (@FMeasure.eval capture (@FMeasure.density capture (@FMeasure.count capture (@Finset.univ capture (@Fintype.ofFinite capture (HFinset.univ._proof_1
         (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit capture) capture_1))))) w
         (density._proof_1 (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => FMeasure ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type)
         fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => FMeasure ρ.2) => ρ.1.2 → Real) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) =>
         FMeasure ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => FMeasure ρ.2) => ρ.1.2 → Real) => ∀ (i : ρ.1.1.2), @Membership.mem ρ.1.1.2 (Finset ρ.1.1.2)
         (@SetLike.instMembership (Finset ρ.1.1.2) ρ.1.1.2 (@Finset.instSetLike ρ.1.1.2)) (@FMeasure.supp ρ.1.1.2 ρ.1.2) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ρ.2 i)) (@Sigma.mk
         (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => FMeasure ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun
         (ρ : PUnit.{1}) => Type) => FMeasure ρ.2) => ρ.1.2 → Real) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => FMeasure ρ.2) (@Sigma.mk PUnit.{1} (fun
         (ρ : PUnit.{1}) => Type) PUnit.unit capture) (@FMeasure.count capture (@Finset.univ capture (@Fintype.ofFinite capture (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit capture) capture_1)))))) w) capture_2))) fun (x : capture) => f x) (@FMeasure.eval capture
         (@FMeasure.count capture (@Finset.univ capture (@Fintype.ofFinite capture (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2)
         (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit capture) this))))) fun (i : capture) => @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (w i) (f i)) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q18 := fun (q16 : NSA.Obj.El F.index) (q17 : q16 ∈ supp (count (HFinset.univ F.index))) => n q16
          have q23 := @supp._proof_1 F.index (count (HFinset.univ F.index))
          have q54 := @eval._proof_1 F.index μ (opackOn (HFinset.pred (supp μ)) (ieval f))
          have q81 := @eval._proof_1 F.index (count (HFinset.univ F.index)) (opackOn (HFinset.pred (supp (count (HFinset.univ F.index)))) fun i => ieval w i * ieval f i)
          have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 F.index q2) => have q4 := (Transfer.tr_fact (IsHFinite F.index) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q119 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) =>
            have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ F.index _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _
            (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q5.stage Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q117 := (fun (q10 : Reidx q5.stage)
            (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → ℝ) (q12 : Rep q10.stage w q11) => have q13 := (Transfer.tr_fact (IsHFinite F.index) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ F.index _ (Rep.reidx q3 q5) q10))) :); have q116 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run (q10.run
            (q14.run i))))) => have q43 := (fun (q19 : NSA.Obj.El F.index) (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q14.run (q20.run i))))) (q22 : Rep q20.stage q19 q21) => have q25 := (fun
            (q24 : ShelfModel.Sample) => q15 (q20.run q24) :); have q26 := (@Transfer.Prog.models_assumeProof q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty F.index) this (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q20.run i))))⟩) q25 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx _ _ _ F.index _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q14) q20)) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q26 :); have q28 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q5) q10) q14) q20 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ F.index _ (fun i => q2 (q5.run (q10.run (q14.run (q20.run i)))))
            (@Transfer.Prog.models_empty q20.stage) q28 :); have q30 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset F.index) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty F.index) (HFinset.univ F.index) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q20.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run (q14.run
            (q20.run i))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q20.run i))))))) q29 q27 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 F.index (HFinset.univ F.index)) _ q30 :);
            have q32 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure F.index) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) (count
            (HFinset.univ F.index)) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q20.run i))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run (q14.run (q20.run i))))) (@Finset.univ (q2 (q5.run (q10.run
            (q14.run (q20.run i))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q20.run i)))))))) q29 q31 :); have q33 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset F.index)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) (supp (count (HFinset.univ F.index))) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q20.run i))))⟩) (fun
            (i : ShelfModel.Sample) => @FMeasure.supp (q2 (q5.run (q10.run (q14.run (q20.run i))))) (@FMeasure.count (q2 (q5.run (q10.run (q14.run (q20.run i))))) (@Finset.univ (q2 (q5.run (q10.run (q14.run (q20.run i))))) (Fintype.ofFinite
            (q2 (q5.run (q10.run (q14.run (q20.run i))))))))) q29 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q32) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) F.index _ q19 _ q21 q33 q22 :);
            have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q20.stage)
            (@Transfer.tr_std q20.stage ℝ 0) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q29 (@Transfer.tr_std q20.stage Type ℝ) :);
            have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr F.index (fixed ℝ)) _ w _ (fun i => q11 (q14.run (q20.run i))) q37 (Rep.reidx (Rep.reidx q12 q14) q20) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) F.index _ q19 _ q21 q38 q22 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 F.index (fixed ℝ) w q19) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval w q19) _
            (fun i => q11 (q14.run (q20.run i)) (q21 i)) q36 q40 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :); (Transfer.tr_arrow _ _ _ _ q35 q42 :) :); have q44 := (Transfer.tr_all _ _ (fun i => i ∈ supp
            (count (HFinset.univ F.index)) → 0 ≤ ieval w i) (fun (i : ShelfModel.Sample) => fun (x40 : q2 (q5.run (q10.run (q14.run i)))) => (@Membership.mem (q2 (q5.run (q10.run (q14.run i)))) (Finset (q2 (q5.run (q10.run (q14.run i))))) _
            (@FMeasure.supp (q2 (q5.run (q10.run (q14.run i)))) (@FMeasure.count (q2 (q5.run (q10.run (q14.run i)))) (@Finset.univ (q2 (q5.run (q10.run (q14.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run i)))))))) x40) → 0 ≤ q11
            (q14.run i) x40) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q14) q43 :); have q114 := (fun (q45 : Reidx q14.stage) (q46 : ∀ (i : ShelfModel.Sample), ∀ (x42 : q2 (q5.run (q10.run (q14.run (q45.run i))))), (@Membership.mem (q2
            (q5.run (q10.run (q14.run (q45.run i))))) (Finset (q2 (q5.run (q10.run (q14.run (q45.run i)))))) _ (@FMeasure.supp (q2 (q5.run (q10.run (q14.run (q45.run i))))) (@FMeasure.count (q2 (q5.run (q10.run (q14.run (q45.run i)))))
            (@Finset.univ (q2 (q5.run (q10.run (q14.run (q45.run i))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q45.run i))))))))) x42) → 0 ≤ q11 (q14.run (q45.run i)) x42) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q5) q10) q14) q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ F.index _ (fun i => q2 (q5.run (q10.run (q14.run (q45.run i)))))
            (@Transfer.Prog.models_empty q45.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q48 (@Transfer.tr_std q45.stage Type ℝ) :);
            have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q112 := (fun (q51 : Reidx q45.stage) (q52 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q14.run (q45.run (q51.run i))))) → ℝ)
            (q53 : Rep q51.stage f q52) => have q56 := (fun (q55 : ShelfModel.Sample) => q46 (q51.run q55) :); have q58 := (fun (q57 : ShelfModel.Sample) => q6 (q10.run (q14.run (q45.run (q51.run q57)))) :);
            have q59 := (@Transfer.Prog.models_assumeProof q51.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) this (fun i =>
            ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))⟩) q58 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ F.index _ q47 q51)) :);
            have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ F.index _ (fun i => q2 (q5.run (q10.run (q14.run
            (q45.run (q51.run i)))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ _ _ F.index _ q47 q51) :); have q62 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset F.index)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) (HFinset.univ F.index) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))⟩) (fun
            (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))))) q61 q60 :);
            have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 F.index (HFinset.univ F.index)) _ q62 :); have q64 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure F.index)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) (count (HFinset.univ F.index)) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))⟩) (fun
            (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q45.run
            (q51.run i))))))))) q61 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr F.index (fixed ℝ)) _ w _ (fun i => q11 (q14.run (q45.run (q51.run i)))) q64 (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w _
            (Rep.reidx q12 q14) q45) q51) :); have q66 := (@Transfer.Prog.models_assumeProof q51.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) × (ρ.1.2 → ℝ)) (fun ρ => ∀ i ∈ FMeasure.supp ρ.1.2, 0 ≤ ρ.2 i) (∀ i ∈ supp (count
            (HFinset.univ F.index)), 0 ≤ ieval w i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (Arr F.index (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
            (HMeasure F.index) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) (count (HFinset.univ F.index))) w) q18 (fun (i : ShelfModel.Sample) => @Sigma.mk
            ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))⟩) (@FMeasure.count (q2 (q5.run
            (q10.run (q14.run (q45.run (q51.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))))))) (q11 (q14.run (q45.run
            (q51.run i))))) q56 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (density._proof_2 _ _ q18) _ q66 :); have q68 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure F.index)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) μ (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))⟩) (fun (i : ShelfModel.Sample) =>
            @FMeasure.density (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (@FMeasure.count (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i))))))
            (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i))))))))) (q11 (q14.run (q45.run (q51.run i)))) (@density._proof_1 (@Subtype.mk ((ρ : (ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) × (ρ.1.2 → ℝ)) (fun ρ =>
            ∀ i ∈ FMeasure.supp ρ.1.2, 0 ≤ ρ.2 i) (@Sigma.mk ((ρ : (_ : PUnit.{1}) × Type) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run
            (q51.run i)))))⟩) (@FMeasure.count (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q45.run
            (q51.run i)))))))))) (q11 (q14.run (q45.run (q51.run i))))) (q46 (q51.run i))))) q61 q67 :); have q78 := (fun (q69 : NSA.Obj.El F.index) (q70 : Reidx q51.stage) (q71 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q14.run
            (q45.run (q51.run (q70.run i))))))) (q72 : Rep q70.stage q69 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ F.index _ (fun i => q2 (q5.run (q10.run (q14.run (q45.run (q51.run
            (q70.run i))))))) (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ _ _ F.index _ (@Rep.reidx _ _ _ F.index _ q47 q51) q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
            (fun i => ℝ) q73 (@Transfer.tr_std q70.stage Type ℝ) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr F.index (fixed ℝ)) _ f _ (fun i => q52 (q70.run i)) q74 (@Rep.reidx _ _ _ f q52 q53 q70) :);
            have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) F.index _ q69 _ q71 q75 q72 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 F.index (fixed ℝ) f q69) _ q76 :) :); have q79 := (opackOn_rep _ _ (ieval f) _ _ _
            (@Rep.reidx _ _ _ F.index _ q47 q51) (@Transfer.tr_std q51.stage Type ℝ) q78 (HFinset.pred (supp μ)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr F.index (fixed ℝ)) _ (opackOn (HFinset.pred (supp μ))
            (ieval f)) _ (fun i x => q52 i x) q68 q79 :); have q83 := (fun (q82 : ShelfModel.Sample) => q15 (q45.run (q51.run q82)) :); have q84 := (@Transfer.Prog.models_assumeProof q51.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
            Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) this (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))⟩) q83 q61 :);
            have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q84 :); have q86 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset F.index)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) (HFinset.univ F.index) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))⟩) (fun
            (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))))) q61 q85 :);
            have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 F.index (HFinset.univ F.index)) _ q86 :); have q88 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure F.index)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty F.index) (count (HFinset.univ F.index)) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))⟩) (fun
            (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (@Finset.univ (q2 (q5.run (q10.run (q14.run (q45.run (q51.run i)))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q14.run (q45.run
            (q51.run i))))))))) q61 q87 :); have q104 := (fun (q89 : NSA.Obj.El F.index) (q90 : Reidx q51.stage) (q91 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q14.run (q45.run (q51.run (q90.run i)))))))
            (q92 : Rep q90.stage q89 q91) => have q93 := (@instMulHy._proof_1 ℝ Real.instMul (ieval w q89) (ieval f q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ F.index _ (fun i => q2 (q5.run
            (q10.run (q14.run (q45.run (q51.run (q90.run i))))))) (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ _ _ F.index _ (@Rep.reidx _ _ _ F.index _ q47 q51) q90) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q94 (@Transfer.tr_std q90.stage Type ℝ) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr F.index (fixed ℝ)) _ w _ (fun i => q11 (q14.run (q45.run
            (q51.run (q90.run i))))) q95 (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w _ (Rep.reidx q12 q14) q45) q51) q90) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) F.index _ q89 _ q91 q96 q92 :);
            have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 F.index (fixed ℝ) w q89) _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval w q89) _ (fun i => q11 (q14.run (q45.run (q51.run
            (q90.run i)))) (q91 i)) (@Transfer.Prog.models_empty q90.stage) q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr F.index (fixed ℝ)) _ f _ (fun i => q52 (q90.run i)) q95
            (@Rep.reidx _ _ _ f q52 q53 q90) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) F.index _ q89 _ q91 q100 q92 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 F.index
            (fixed ℝ) f q89) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval f q89) _ (fun i => q52 (q90.run i) (q91 i)) q99 q102 :); (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q103 :) :);
            have q105 := (opackOn_rep _ _ (fun i => ieval w i * ieval f i) _ _ (fun i i_1 => q11 (q14.run (q45.run (q51.run i))) i_1 * q52 i i_1) (@Rep.reidx _ _ _ F.index _ q47 q51) (@Transfer.tr_std q51.stage Type ℝ) q104 (HFinset.pred
            (supp (count (HFinset.univ F.index)))) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr F.index (fixed ℝ)) _ (opackOn (HFinset.pred (supp (count (HFinset.univ F.index)))) fun i => ieval w i * ieval f i) _
            (fun i i_1 => q11 (q14.run (q45.run (q51.run i))) i_1 * q52 i i_1) q88 q105 :); have q107 := (Transfer.tr_eq _ _ (heval μ (ieval f)) (hsum fun i => ieval w i * ieval f i) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q80)
            (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q106) :); have q110 := (fun (q108 : ShelfModel.Sample) => q0 _ (q6 (q10.run (q14.run (q45.run (q51.run q108))))) _ (q15 (q45.run (q51.run q108))) (q46 (q51.run q108)) (q52 q108) :);
            (Transfer.doneBase q51.stage _ (Transfer.finish _ _ q107 q110) :) :); (Transfer.discharge _ _ (Arr F.index (fixed ℝ)) _ _ q50 q112 :) :); (Transfer.dischargeProof _ _ _ (id q18) _ q44 q114 :) :);
            (Transfer.dischargeProof _ _ _ this _ q13 q116 :) :); (Transfer.discharge _ _ (Arr F.index (fixed ℝ)) _ _ q9 q117 :) :); (Transfer.dischargeProof _ _ _ (id this) _ q4 q119 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :)
          exact Transfer.doneClose _ _ q123); clear w n h this μ f l m; intro capture capture w this capture f); rfl
    rw [e]; exact mean_approx V F w h l m
  have mg : g.ModMass μ := by
    have one := k (f := fun _ => 1) (by exact fun I => plot_fun fun J r x a => legal_auto 1 J) (fun _ => g.mod_one)
    simp only [heval_one,Scale.res_one,one_mul,F.sum_mass] at one
    exact ⟨by (set_option backward.isDefEq.respectTransparency false in
               let q2 := mass μ
               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
               let q6 := Scale.R.val V.unit
               let q7 := Tropic.Op.inv q5 q6
               have q11 := fun (q3 : Tropic.Good q5 false false q6) => have q8 := (Iff.mpr (Tropic.Step.inv_good q5 q6 q7 rfl false false) q3 :); have q9 := (Iff.mp (Tropic.Step.inv_good q5 q6 q7 rfl true true)
                 (Tropic.Step.of_zero _ _ true q8) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                          (@pos G κ C g V)) q9 :)
               let q12 := Tropic.Step.one q5
               have q13 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q12 (@Scale.R.mod G V.unit) q11
               let q15 := Tropic.Step.two q5
               let q16 := q2 - Scale.R.val (rel V (dim V.carrier))
               let q17 := Scale.R.val (dim V.carrier) / q6
               let q18 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q2) (Tropic.fork q5 2 (fun h => q16) fun h => q17) }
               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 2 q16 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q17 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 7 rfl rfl) (Tropic.Op.subRow q5 q2 q17)
               have q20 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q19)
               have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q12 q16) (@Iff.refl _) one
               have q36 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
               have q38 := fun (q1 : ¬Scale.Mod g q2) => have q26 := (fun (q21 : Tropic.Cmp q5 q15 q2 q17) => have q22 := (Tropic.Step.cmp_link _ _ _ _ q21 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q12 q1) :);
                 have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 3 q17 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q12 7 rfl rfl) (@small_dim G g κ C V) q22 (Tropic.Mag.rootMark q5 (Scale.v g)) :);
                 have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q17 7 rfl rfl) q21 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q12 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                 have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q12 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 7 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) (@Tropic.checked q5 q18 _ 7 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q25 :) :); have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q18 3 q17 7 rfl rfl) q26 :); have q31 := (fun (q14 : ¬Tropic.Cmp q5 q15 q2 q16) =>
                 have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q18 2 q16 7 rfl rfl) q14 :); have q29 := (Tropic.Lin.plus q5 q18 false q2 (Tropic.Pack.spot (Nat.pow 7 3)) q27 (Tropic.Pack.spot
                 (Nat.pow 7 2)) q28 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q20 _ q29) 0 (@Tropic.checked q5 q18 _ 7 rfl rfl) (Tropic.Step.cmp_z q5
                 (Scale.v g) q2 q12 q1) :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q12 q1) :); have q34 := (Tropic.Mag.strong _ _ (Scale.v g) _ _ _
                 (Tropic.spot_intro q5 q18 2 q16 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q12 7 rfl rfl) q33 q32 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 7 rfl rfl) _ _
                 (Tropic.spot_intro q5 q18 2 q16 7 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q12 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro q5 q18 0 q12 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 7 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :)
               exact Classical.byContradiction q38)⟩
  refine ⟨⟨μ, ?_⟩⟩
  intro f l m
  have e := reval_approx μ l (fun i => Scale.res_approx (m i))
  unfold read
  apply Scale.res_eq
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Frame.small G κ C V.carrier F
   let q3 := Scale.R.val (rel V (Scale.sum fun i => Scale.res G (f i) * Frame.mass F i))
   let q4 := Scale.R.val (reval μ fun i => Scale.res g (f i))
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := q3 - q4
   let q10 := heval μ f - q4
   let q11 := Tropic.Step.one q7
   let q12 := Scale.R.val V.unit
   let q13 := Scale.R.val (Scale.sum fun i => Scale.res G (f i) * Frame.mass F i) / q12
   let q14 := heval μ f - q3
   let q15 := Tropic.Step.cost q7 (Scale.v g)
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 := Tropic.Op.sub q7 2 (Scale.v g)
   let q18 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q11) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q4) fun h => q13))) (Tropic.fork q7 7
     (Tropic.fork q7 5 (fun h => q14) (Tropic.fork q7 6 (fun h => heval μ f) fun h => q15)) (Tropic.fork q7 8 (fun h => Scale.v g) (Tropic.fork q7 9 (fun h => 2) fun h => q17))) }
   have q19 := Tropic.spot_intro q7 q18 6 (heval μ f) 13 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 5 q14 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q13 13 rfl rfl) _ _ q19 (Tropic.Op.subRow q7 (heval μ f) q13)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q4 13 rfl rfl) _ _ q19 (Tropic.Op.subRow q7 (heval μ f) q4)
   have q22 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ q9 _ (@Tropic.spot_intro q7 _ 2 q9 13 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 3 q4 13 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ q4)) _ q22
   have q25 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q11 q14) (@Iff.refl _) (k l m)
   let q29 := Tropic.Op.inv q7 q12
   have q33 := fun (q28 : Tropic.Good q7 false false q12) => have q30 := (Iff.mpr (Tropic.Step.inv_good q7 q12 q29 rfl false false) q28 :); have q31 := (Iff.mp (Tropic.Step.inv_good q7 q12 q29 rfl true true)
     (Tropic.Step.of_zero _ _ true q30) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q31 :)
   have q34 := Tropic.Step.cmp_link q7 (Scale.v G) q12 q11 (@Scale.R.mod G V.unit) q33
   have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl)
   have q37 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q36)
   have q38 := Tropic.spot_intro q7 q18 8 (Scale.v g) 13 rfl rfl
   have q42 := fun (q40 : Tropic.Good q7 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
   have q51 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.rscale q7 q18 _ _ (@Tropic.spot_intro q7 q18 9 _ 13 rfl rfl) q11 _ (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
     (@Tropic.Lin.radd q7 q18 q17 _ (@Tropic.spot_intro q7 q18 10 q17 13 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro q7 q18 9 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q52 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 2 (Scale.v g)) (Scale.two_le g)
   have q53 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q18 10 q17 13 rfl rfl) q52
   have q56 := fun (q50 : ¬Tropic.Promo q7 true q11 (Scale.v g)) => have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q50) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 10))) q53 :); (Tropic.Lin.finish q7 q18 true q11 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 8)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q51 _ q54) 1 (@Tropic.checked q7 q18 _ 13 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
   have q58 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) (@le G κ C g V) (Tropic.Step.cmp_link _ q8 _ _ q57 q34) (Tropic.Mag.rootMark q7 (Scale.v G))
   have q71 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v g) q11 q10) (@Iff.refl _) e
   have q74 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q76 := fun (q1 : ¬AlmostEq (Scale.v g) q3 q4) => have q27 := (fun (q26 : ¬Tropic.Cmp q7 (Scale.v g) q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q34 :);
     have q63 := (fun (q24 : Tropic.Cmp q7 q8 q9 q14) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5 q14 13 rfl rfl) q24 q35 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
     have q48 := (fun (q39 : Tropic.Cmp q7 q8 q15 q11) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 7 q15 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) q39 q42 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
     have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 7 q15 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q43) (@Tropic.checked q7 q18 _ 13 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q9 13 rfl rfl) (Classical.byContradiction q27) q34 q44 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 5 q14 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q24 q35) _ (Tropic.Mag.plus _ _ _ _ q45 _ q46) (@Tropic.checked q7 q18 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
     have q49 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q18 7 q15 13 rfl rfl) _ _ q38 (Tropic.Step.cost_ub _ _ q48) q42 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q59 := (Tropic.Mag.plus _ _ _ _ q37 _
     (Tropic.Mag.plus _ _ _ _ q49 _ q58) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q18 7 q15 13 rfl rfl) _ q59 (@Tropic.checked q7 q18 _ 13 rfl rfl) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q9 13 rfl rfl) (Classical.byContradiction q27) q34 q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 5 q14 13 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q24 q35) _ (Tropic.Mag.plus _ _ _ _ q61 _ q46) (@Tropic.checked q7 q18 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :);
     have q64 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q18 5 q14 13 rfl rfl) q63 :); have q69 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 q10) => have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q18 0 q10 13 rfl rfl) q5 :); have q66 := (Tropic.Lin.plus q7 q18 false q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q64 (Tropic.Pack.spot (Nat.pow 13 0)) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q9 _ q23) _ q66 :); (Tropic.Lin.finish q7 q18 false q9 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q7 _ 2 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
     (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q67 0 (@Tropic.checked q7 q18 _ 13 rfl rfl) q35 :) :);
     have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) q35 :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q9 13 rfl rfl)
     (Classical.byContradiction q27) q34 (Tropic.Mag.rootMark q7 (Scale.v g)) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 0 q10 13 rfl rfl)
     (Classical.byContradiction q69) q35 (Tropic.Mag.twoMark q7 (Scale.v g)) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q11 13 rfl rfl) q71 q70 _
     (Tropic.Mag.plus _ _ _ _ q72 _ q73) q74 :); (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

/-- A complete reading of a point on the atoms. -/
def Displays (p : V.Point) (f : F.index → g.R) : Prop :=
  ∃ X hx, ∃ (x : F.Code X), p = V.showFlag X hx ∧
    (∀ i, g.Mod (x.val i)) ∧ f = fun i => g.res (x.val i)

namespace Displays
variable {V F} {p q : V.Point} {f k : F.index → g.R}

theorem legal (h : V.Displays F p f) : Legal f :=
  let ⟨_,_,_,_,m,e⟩ := h
  e ▸ Scale.legal_res_of_mod (by (rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => p4_3.legal_val I)) m

theorem constant (a) : V.Displays F (V.constant a) (fun _ => a) := by
  have e := V.show_const a.mod (ma := V.up a.mod)
  rw [Scale.res_val] at e
  exact ⟨_,_,F.const _ _,e.symm,fun _ => a.mod,by simp⟩

theorem add (h : V.Displays F p f) (j : V.Displays F q k) :
    V.Displays F (p + q) (fun i => f i + k i) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.add y,(V.show_add ..).symm,fun i => (m i).add (n i),
    funext (fun i => (Scale.res_add (m i) (n i)).symm)⟩

theorem inf (h : V.Displays F p f) (j : V.Displays F q k) :
    V.Displays F (p ⊓ q) (fun i => min (f i) (k i)) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.inf y,(V.show_inf ..).symm,fun i => (m i).min (n i),
    funext (fun i => (Scale.res_min (m i) (n i)).symm)⟩

theorem sup (h : V.Displays F p f) (j : V.Displays F q k) :
    V.Displays F (p ⊔ q) (fun i => max (f i) (k i)) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  exact ⟨_,_,x.sup y,(V.show_sup ..).symm,fun i => (m i).max (n i),
    funext (fun i => (Scale.res_max (m i) (n i)).symm)⟩

theorem smul (a) (h : V.Displays F p f) :
    V.Displays F (a • p) (fun i => max a 0 * f i) := by
  obtain ⟨_,hx,x,rfl,m,rfl⟩ := h
  have e := V.show_scale hx a.mod (ma := V.up a.mod)
  rw [Scale.res_val] at e
  refine ⟨_,_,x.scale _ _,e.symm,fun i => (a.mod.max g.mod_zero).mul (m i),?_⟩
  funext i
  rw [Frame.Code.val_scale, Scale.res_mul (a.mod.max g.mod_zero) (m i),
    Scale.res_max a.mod g.mod_zero,Scale.res_val,Scale.res_zero]

variable (r : Receipt V F)

theorem pairing (h : V.Displays F p f) (j : V.Displays F q k) :
    V.pairing p q = reval r.μ (fun i => f i * k i) := by
  obtain ⟨_,_,x,rfl,m,rfl⟩ := h
  obtain ⟨_,_,y,rfl,n,rfl⟩ := j
  have e := r.total (f := fun i => x.val i * y.val i) (by exact fun I => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (x.legal_val J) ‹Plot x_1›)) (Plot.app (y.legal_val J) ‹Plot x_1›)))
    (fun i => (m i).mul (n i))
  simp only [Scale.res_mul (x.mod _) (y.mod _),Scale.res_mul (m _) (n _)] at e
  rw [pairing_show,x.pair y]; exact e

theorem le (h : V.Displays F p f) (j : V.Displays F q k) :
    p ≤ q ↔ ∀ᶠ i in Scale.ae.{0} g r.μ, f i ≤ k i := by
  have lf : Legal f := h.legal
  have lk : Legal k := j.legal
  suffices p ≤ q ↔ reval r.μ (fun i => max (f i - k i) 0) = 0 by
    rw [this,reval_eq_zero_iff.{0} (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_max J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (lf J) ‹Plot x›)) (Plot.app (lk J) ‹Plot x›))) (legal_auto 0 J))
      (.of_forall (fun _ => le_max_right ..))]
    exact eventually_congr (.of_forall (fun i => by simp))
  obtain ⟨_,hx,x,rfl,m,rfl⟩ := h
  obtain ⟨_,hy,y,rfl,n,rfl⟩ := j
  have e := r.total (f := fun i => max (x.val i - y.val i) 0) (by exact fun I => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (x.legal_val J) ‹Plot x_1›)) (Plot.app (y.legal_val J) ‹Plot x_1›)))) (legal_auto 0 J)))
    (fun i => ((m i).sub (n i)).max g.mod_zero)
  simp only [Scale.res_max ((x.mod _).sub (y.mod _)) G.mod_zero,
    Scale.res_max ((m _).sub (n _)) g.mod_zero,Scale.res_sub (x.mod _) (y.mod _),
    Scale.res_sub (m _) (n _),Scale.res_zero] at e
  rw [V.show_le,← V.read_eq_zero (V.small_over hx hy),x.over y,← e]
  rfl

def joint (hf : V.Displays F p f) (hk : V.Displays F q k) :
    Arena.Joint V.weight V.constant V.pairing p q where
  Rep a u := V.Displays F a (fun i => u (f i) (k i))
  Stat s u := Legal (fun i => u (f i) (k i)) ∧ s = reval r.μ (fun i => u (f i) (k i))
  AE t := ∀ᶠ i in Scale.ae.{0} g r.μ, t (f i) (k i)
  of_all h := .of_forall (fun _ => h _ _)
  mp := Eventually.mp
  rep_X := hf
  rep_Y := hk
  rep_const := constant
  rep_inf := inf
  rep_sup := sup
  rep_add := add
  rep_smul a := smul a
  rep_le := le r
  stat_pair := by
    intro _ u _ v h j
    have lh : Legal (fun i => u (f i) (k i)) := legal h
    have lj : Legal (fun i => v (f i) (k i)) := legal j
    exact ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (lh J) ‹Plot x›)) (Plot.app (lj J) ‹Plot x›), pairing r h j⟩
  stat_mass := ⟨by exact fun I => plot_fun fun J r x a => legal_auto 1 J,by
    rw [weight_eq]
    simpa using r.total (f := fun _ => 1) (by exact fun I => plot_fun fun J r x a => legal_auto 1 J) (fun _ => g.mod_one)⟩
  stat_add := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
    exact ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (l J) ‹Plot x›)) (Plot.app (m J) ‹Plot x›),(reval_add _ l m).symm⟩
  stat_mul := by
    rintro c _ _ ⟨l,rfl⟩
    exact ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto c J)) (Plot.app (l J) ‹Plot x›),by 
                                                     (suffices qqq0 : (by rename_i qqi1; exact (∀ (i : NSA.Obj.El F.index), c * qqi1 (f i) (k i) = (fun x y => c * qqi1 x y) (f i) (k i)) : Prop) from (by
                                                         rename_i qqi1
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have qq4 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El F.index) (qq3 : Plot qq2) => Plot.app (l qq1) qq3
                                                         have qq5 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x =>
                                                           Scale.instLawRWitnessInternalSpaceDyn g) (fun i => qqi1 (f i) (k i)) qq4
                                                         have qq6 := @Receipt.finite G g κ C V F r
                                                         have qq7 := @Scale.Small.testable _ _ (@Frame.small G κ C V.carrier F)
                                                         have qq8 := @slim_of_testable _ r.μ qq7
                                                         have qq9 := @Sums.self (Scale.R g) Scale.instFieldR (NSA.Obj.El F.index) (reval r.μ) (instSummatorRElReval r.μ) (fun i => qqi1 (f i) (k i)) qq5
                                                         have qq14 := fun (qq10 : Probe) (qq11 : NSA.Obj.El qq10.obj → NSA.Obj.El F.index) (qq12 : Plot qq11) => have qq13 := (Plot.app (@Scale.legal_mul g qq10) (@legal_auto _ _ _
                                                           (Scale.instAllLegalR g) c qq10) :); (Plot.app qq13 (Plot.app (l qq10) qq12) :)
                                                         have qq15 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x =>
                                                           Scale.instLawRWitnessInternalSpaceDyn g) (fun i => c * qqi1 (f i) (k i)) qq14
                                                         have qq16 := @Sums.self (Scale.R g) Scale.instFieldR (NSA.Obj.El F.index) (reval r.μ) (instSummatorRElReval r.μ) (fun i => c * qqi1 (f i) (k i)) qq15
                                                         have qq17 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq8 qq6 _ (@instSupportSupp F.index r.μ)
                                                         have qq18 := @Scale.instIsStrictOrderedRingR g
                                                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq (reval r.μ) false) _ _ _ _ (Sums.mul_left _ c qq9) qq16 True.intro qqq0)); intro; rfl⟩
  stat_le := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ h
    (suffices qqq0 : (by rename_i qqi1 qqi2; exact (∀ᶠ (i : NSA.Obj.El F.index) in Scale.ae g r.μ, (fun i => qqi1 (f i) (k i) ≤ qqi2 (f i) (k i)) i) : Prop) from (by
        rename_i qqi1 qqi2
        set_option backward.isDefEq.respectTransparency false in
        have qq4 := fun (qq1 : Probe) (qq2 : NSA.Obj.El qq1.obj → NSA.Obj.El F.index) (qq3 : Plot qq2) => Plot.app (l qq1) qq3
        have qq5 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i => qqi1 (f i)
          (k i)) qq4
        have qq6 := @Receipt.finite G g κ C V F r
        have qq7 := @Scale.Small.testable _ _ (@Frame.small G κ C V.carrier F)
        have qq8 := @slim_of_testable _ r.μ qq7
        have qq9 := @Sums.self (Scale.R g) Scale.instFieldR (NSA.Obj.El F.index) (reval r.μ) (instSummatorRElReval r.μ) (fun i => qqi1 (f i) (k i)) qq5
        have qq13 := fun (qq10 : Probe) (qq11 : NSA.Obj.El qq10.obj → NSA.Obj.El F.index) (qq12 : Plot qq11) => Plot.app (m qq10) qq12
        have qq14 := @legal_fun (NSA.Obj.El F.index) (fun x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn F.index) (fun x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i => qqi2 (f i)
          (k i)) qq13
        have qq15 := @Sums.self (Scale.R g) Scale.instFieldR (NSA.Obj.El F.index) (reval r.μ) (instSummatorRElReval r.μ) (fun i => qqi2 (f i) (k i)) qq14
        have qq16 := @instAttainsRElRevalTrueEventuallyAe _ qq7 _ _ qq6
        have qq17 := @Scale.instIsStrictOrderedRingR g
        exact @Sums.along _ _ _ _ _ LE.le true (Attains.instAscendLe (reval r.μ) true) _ _ _ _ qq9 qq15 True.intro qqq0)); exact h
  strict := by
    rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ h e
    exact ae_eq_of_reval_ge.{0} l m h e

end Displays

theorem displays_pair (p q : V.Point) :
    ∃ F, ∃ f k, V.Displays F p f ∧ V.Displays F q k := by
  obtain ⟨X,hx,rfl⟩ := V.show_surj p
  obtain ⟨Y,hy,rfl⟩ := V.show_surj q
  obtain ⟨b,n,m,u,w⟩ := hx.both hy
  obtain ⟨_,su,l⟩ := u.trim (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := Tropic.Op.sub q3 (-b) b
                                 have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 0 (-b) 11 rfl rfl
                                 have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 1 b 11 rfl rfl
                                 have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 2
                                   (Tropic.Step.zero q3) 11 rfl rfl
                                 have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q3 b)
                                 have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 11 rfl rfl) b _ q6 _ _ q5 (@Tropic.Op.subRow q3 _ b))
                                 have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                 have q11 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                 have q12 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 (Tropic.Step.of_zero _ _ true q11)
                                 have q13 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q6 n) 2
                                 have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q12 _ q13
                                 have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) _ q14
                                 have q19 := fun (q1 : ¬-b ≤ b) => have q17 := (fun (q16 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ b) q16) :);
                                   (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) true q4 true (Tropic.Pack.spot
                                      (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                      (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) q15 0
                                      (@Tropic.checked q3 _ _ 11 rfl rfl) q17 :)
                                 exact Classical.byContradiction q19)) (V.up m.neg) (V.up m)
  obtain ⟨_,sw,r⟩ := w.trim (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := Tropic.Op.sub q3 (-b) b
                                 have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 0 (-b) 11 rfl rfl
                                 have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 1 b 11 rfl rfl
                                 have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) 2
                                   (Tropic.Step.zero q3) 11 rfl rfl
                                 have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.negRow q3 b)
                                 have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 11 rfl rfl) b _ q6 _ _ q5 (@Tropic.Op.subRow q3 _ b))
                                 have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                 have q11 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                 have q12 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 (Tropic.Step.of_zero _ _ true q11)
                                 have q13 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q6 n) 2
                                 have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q12 _ q13
                                 have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) _ q14
                                 have q19 := fun (q1 : ¬-b ≤ b) => have q17 := (fun (q16 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ b) q16) :);
                                   (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -b) fun h => b) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => q4) }) true q4 true (Tropic.Pack.spot
                                      (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                      (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) q15 0
                                      (@Tropic.checked q3 _ _ 11 rfl rfl) q17 :)
                                 exact Classical.byContradiction q19)) (V.up m.neg) (V.up m)
  obtain ⟨F,x,y,_,memX,memY,_⟩ := su.frame sw
  exact ⟨F,_,_,
    ⟨_,_,x,rfl,fun i => by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := x.val i
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.two q5
                            let q7 := Tropic.Step.one q5
                            let q9 := Tropic.Op.sub q5 q2 b
                            let q10 := Tropic.Step.zero q5
                            let q11 := Tropic.Op.sub q5 (-b) q2
                            let q12 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => b) (Tropic.fork q5 1 (fun h => q2) fun h => q9)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q7) fun h => -b)
                              (Tropic.fork q5 5 (fun h => q10) fun h => q11)) }
                            have q16 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                            have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 4 (-b) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 q10 15 rfl rfl) (Tropic.Op.negRow q5 b)
                            have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 6 q11 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) _ _
                              (Tropic.spot_intro q5 q12 4 (-b) 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (@Tropic.Lin.radd q5 q12 q9 _ (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) b _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) q2 _
                              (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 b)))
                            have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                            have q23 := Tropic.Lin.ofGood q5 q12 true q9 false q10 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q12 5 q10 15 rfl rfl) q22
                            have q24 := Tropic.Lin.plus q5 q12 true q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Lin.ofZero _ _ true q9 _ q21)
                              (Tropic.Pack.spot (Nat.pow 15 5)) q23
                            have q27 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 (-b) q2) (And.left (l _ (memX i)))
                            have q28 := Tropic.Lin.ofGood q5 q12 true q9 true q11 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q12 6 q11 15 rfl rfl) q27
                            have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 b)
                            have q47 := fun (q1 : ¬Scale.Mod g q2) => have q8 := (Tropic.Step.cmp_link q5 (Scale.v G) q2 q7 (@Frame.Code.mod G κ C V.carrier F X x i) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) :); have q18 := (fun
                              (q3 : Tropic.Cmp q5 q6 q2 b) => have q13 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) :); have q14 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q7 15 rfl rfl) m q13 (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) q3 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                              have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q14 _ q15) q16 :);
                              (Tropic.Mag.finish _ _ q17 :) :); have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) q18 :); have q38 := (fun (q31 : ¬Tropic.Cmp q5 q6 q2 q9) =>
                              have q33 := (Tropic.Lin.ofSmall q5 q12 false q2 true q9 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) q31 :); have q34 := (Tropic.Lin.plus q5 q12 false q2 (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 0))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q33 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q35) _ q34 :);
                              (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) _ q36 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) :) :); have q41 := (fun
                              (q30 : Tropic.Good q5 true false q9) => have q39 := (Tropic.Step.sign_zero _ _ q30 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 b) (@And.right _ _ (l _ (memX i)))) :); (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) q39 :) :); have q43 := (fun (q19 : ¬Tropic.Cmp q5 q6 q9 b) => have q25 := (Tropic.Lin.ofSmall q5 q12 true q9 true b (Tropic.Pack.spot
                              (Nat.pow 15 0)) (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) q19 :); have q26 := (Tropic.Lin.times q5 q12 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q25 2 :);
                              have q29 := (Tropic.Lin.plus q5 q12 true q9 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q28 :);
                              (Tropic.Lin.finish q5 q12 true q9 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                              (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q29) 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q41 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38)
                              (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q44 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (@Tropic.spot_intro _ _ 0 b 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 15 rfl rfl) q18 q45 _ (@Tropic.Mag.plus q5 q12 q6 _ (@Tropic.Mag.weak q5 q12 q6 q6 q2 _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) q9 _
                              (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q12 q6 q6 q9 _
                              (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) b _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) (Classical.byContradiction q43) q44 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q12 _ 15 rfl rfl) :);
                              (Tropic.Mag.finish _ _ q46 :)
                            exact Classical.byContradiction q47),rfl⟩,
    ⟨_,_,y,rfl,fun i => by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := y.val i
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.two q5
                            let q7 := Tropic.Step.one q5
                            let q9 := Tropic.Op.sub q5 q2 b
                            let q10 := Tropic.Step.zero q5
                            let q11 := Tropic.Op.sub q5 (-b) q2
                            let q12 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => b) (Tropic.fork q5 1 (fun h => q2) fun h => q9)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q7) fun h => -b)
                              (Tropic.fork q5 5 (fun h => q10) fun h => q11)) }
                            have q16 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                            have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 4 (-b) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 q10 15 rfl rfl) (Tropic.Op.negRow q5 b)
                            have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 6 q11 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) _ _
                              (Tropic.spot_intro q5 q12 4 (-b) 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (@Tropic.Lin.radd q5 q12 q9 _ (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) b _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) q2 _
                              (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 b)))
                            have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                            have q23 := Tropic.Lin.ofGood q5 q12 true q9 false q10 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q12 5 q10 15 rfl rfl) q22
                            have q24 := Tropic.Lin.plus q5 q12 true q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Lin.ofZero _ _ true q9 _ q21)
                              (Tropic.Pack.spot (Nat.pow 15 5)) q23
                            have q27 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 (-b) q2) (And.left (r _ (memY i)))
                            have q28 := Tropic.Lin.ofGood q5 q12 true q9 true q11 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q12 6 q11 15 rfl rfl) q27
                            have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 b)
                            have q47 := fun (q1 : ¬Scale.Mod g q2) => have q8 := (Tropic.Step.cmp_link q5 (Scale.v G) q2 q7 (@Frame.Code.mod G κ C V.carrier F Y y i) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) :); have q18 := (fun
                              (q3 : Tropic.Cmp q5 q6 q2 b) => have q13 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) :); have q14 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q7 15 rfl rfl) m q13 (Tropic.Mag.rootMark q5 (Scale.v g)) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) q3 (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                              have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q14 _ q15) q16 :);
                              (Tropic.Mag.finish _ _ q17 :) :); have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) q18 :); have q38 := (fun (q31 : ¬Tropic.Cmp q5 q6 q2 q9) =>
                              have q33 := (Tropic.Lin.ofSmall q5 q12 false q2 true q9 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) q31 :); have q34 := (Tropic.Lin.plus q5 q12 false q2 (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 0))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q33 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q35) _ q34 :);
                              (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) _ q36 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) :) :); have q41 := (fun
                              (q30 : Tropic.Good q5 true false q9) => have q39 := (Tropic.Step.sign_zero _ _ q30 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q2 b) (@And.right _ _ (r _ (memY i)))) :); (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) q39 :) :); have q43 := (fun (q19 : ¬Tropic.Cmp q5 q6 q9 b) => have q25 := (Tropic.Lin.ofSmall q5 q12 true q9 true b (Tropic.Pack.spot
                              (Nat.pow 15 0)) (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) q19 :); have q26 := (Tropic.Lin.times q5 q12 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q25 2 :);
                              have q29 := (Tropic.Lin.plus q5 q12 true q9 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q28 :);
                              (Tropic.Lin.finish q5 q12 true q9 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                              (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q29) 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q41 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38)
                              (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q44 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (@Tropic.spot_intro _ _ 0 b 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 15 rfl rfl) q18 q45 _ (@Tropic.Mag.plus q5 q12 q6 _ (@Tropic.Mag.weak q5 q12 q6 q6 q2 _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) q9 _
                              (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 (Scale.v g) q2 q7 q1) (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q12 q6 q6 q9 _
                              (Tropic.spot_intro q5 q12 2 q9 15 rfl rfl) b _ (Tropic.spot_intro q5 q12 0 b 15 rfl rfl) (Classical.byContradiction q43) q44 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q12 _ 15 rfl rfl) :);
                              (Tropic.Mag.finish _ _ q46 :)
                            exact Classical.byContradiction q47),rfl⟩⟩

theorem jointPoint (p q : V.Point) :
    Nonempty (Arena.Joint V.weight V.constant V.pairing p q) := by
  obtain ⟨_,_,_,h,k⟩ := V.displays_pair p q
  exact ⟨Displays.joint Classical.ofNonempty h k⟩

end OAI.NumberTheory.RankCircuits.HX.Chart
