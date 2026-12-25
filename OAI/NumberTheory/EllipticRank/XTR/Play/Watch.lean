-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Melt
public import OAI.NumberTheory.EllipticRank.XTR.Play.Act

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Tally Gain

theorem singleton_avg {f g : Bank → G.R} (lf : Legal f) (lg : Legal g) (i)
    (m : f i ≼ₐ[jGoal G] 1) (n : g i ≼ₐ[jGoal G] 1)
    (h : ∀ j, j ≠ i → f j =ₐ[jGoal G] g j) :
    ravg f =ₐ[jGoal G] ravg g := by
  classical
  have k : ravg f - ravg g =ₐ[jGoal G]
      ravg (fun j => if i = j then f i - g i else 0) := by
    (suffices q0 : ∀ (i_1 : NSA.Obj.El Bank), AlmostEq (jGoal G) (f i_1 - g i_1) (if i = i_1 then f i - g i else 0) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q4 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Bank) (q3 : Plot q2) => Plot.app (lf q1) q3
        let q5 := Space.witness (internalSpace Dyn)
        have q6 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) q5 (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q4
        have q7 := instHFiniteHFin N
        let q8 := HDist.measure (HDist.unif Bank)
        have q9 := @Scale.Small.testable _ _ (@instSmallBankOfDeep _ qi1)
        have q10 := @HMeasure.slim_of_testable _ q8 q9
        have q11 := @instModMassMeasure Bank G (HDist.unif Bank)
        have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q8) (fun i => f i) q6
        have q16 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El Bank) (q15 : Plot q14) => Plot.app (lg q13) q15
        have q17 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) q5 (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => g i) q16
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q8) (fun i => g i) q17
        have q26 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El Bank) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) Bank q19 :); have q23 := (Plot.app (Plot.app
          (legal_internal_eq q19) q22) (@legal_auto _ _ _ (instAllLegalEl Bank) i q19) :); have q24 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (f i - g i) q19 :); (plot_ite (Plot.app q23 q21) q24 (@legal_auto _ _ _
          (Scale.instAllLegalR G) 0 q19) :)
        have q27 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) q5 (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => if i = i_1 then f i - g i else 0) q26
        have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q8) (fun i_1 => if i = i_1 then f i - g i else 0) q27
        have q29 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (jGoal G) 1
        have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportSupp Bank q8)
        have q31 := @Scale.instIsStrictOrderedRingR G
        have q32 := @instDisplayRElRexpectOfNat _ G _ q10
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false (jGoal G)) _ _ _ _ (Sums.sub _ q12 q18) q28 q29 q0))
    intro j; split_ifs with b
    · subst j; (set_option backward.isDefEq.respectTransparency false in
                let q2 := f i - g i
                have q3 := @Scale.instIsStrictOrderedRingR G
                let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                have q5 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q2 - q2) fun h => q2 }) 0 (q2 - q2) 5 rfl rfl
                have q6 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q2 - q2) fun h => q2 }) 1 q2 5 rfl rfl
                have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q4 q2 q2)
                have q8 := Tropic.Lin.ofZero _ _ false (q2 - q2) _ (Tropic.Lin.rzNeg _ _ _ q7)
                let q10 := Tropic.Step.one q4
                have q14 := fun (q12 : Tropic.Good q4 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                have q17 := fun (q1 : ¬AlmostEq (jGoal G) q2 q2) => have q11 := (fun (q9 : ¬Tropic.Cmp q4 (Scale.res G (Q 505000000)) q10 (q2 - q2)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q11) q14 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q15 :)
                exact Classical.byContradiction q17)
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := f j - g j
       have q3 := @Scale.instIsStrictOrderedRingR G
       let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
       let q5 := Tropic.Step.one q4
       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.res G (Q 505000000)) q5 q2) (@Iff.refl _) (h _ (Ne.symm b))
       let q8 := q2 - 0
       have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => q5) (Tropic.fork q4 2 (fun h => q8) fun h => Tropic.Step.zero q4) }) 2 q8 7 rfl rfl
       have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => q5) (Tropic.fork q4 2 (fun h => q8) fun h => Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
       have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => q5) (Tropic.fork q4 2 (fun h => q8) fun h => Tropic.Step.zero q4) }) 0 q2 7 rfl rfl
       have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Tropic.Step.zero q4))
       have q13 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q12)
       have q14 := Tropic.Lin.ofGood _ _ false q8 false _ _ q10 rfl
       have q24 := fun (q1 : ¬AlmostEq (jGoal G) q2 0) => have q18 := (fun (q17 : ¬Tropic.Cmp q4 (Scale.res G (Q 505000000)) q5 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q19 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q18) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q21 := (fun (q7 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q8 q2) => have q15 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q11 q7 :);
         have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 2 q8 7 rfl rfl) _
         (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q19 :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro _ _ 0 q2 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q6 q22 _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ q5 _ (@Tropic.spot_intro q4 _ 1 q5 7 rfl rfl) q8 _ q9 (Classical.byContradiction q18)
         (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ _ q8 _ q9 q2 _ q11 (Classical.byContradiction q21) q19 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 7 rfl rfl) :);
         (Tropic.Mag.finish _ _ q23 :)
       exact Classical.byContradiction q24)
  conv_rhs at k => rw [Deck.bank_avg _ (by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Bank J)) (legal_auto i J)) ‹Plot x›) (legal_auto (f i - g i) J)
                                             (legal_auto 0 J)), Scale.sum_spike]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := instHFiniteHFin N
   let q3 := Q 505000000
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
   let q9 := Q 506000000
   have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 509000000) q7) (@Iff.refl _) (Q_gap q8)
   have q11 := Tropic.Step.cmp_link q6 (Scale.v polish) (Q 509000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
   have q14 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q3) q9)
   have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
   let q16 := Scale.R.val (Scale.res G q3)
   let q17 := q3 - q16
   let q18 := Tropic.Step.cost q6 q16
   let q19 := Scale.R.val (ravg f) - Scale.R.val (ravg g)
   let q20 := pool.val
   let q21 := Scale.R.val (Scale.res G q20)
   let q22 := Scale.R.val (f i) - Scale.R.val (g i)
   let q23 : (Hy ℝ) := (hnatCast N)⁻¹
   let q24 := q20 - q21
   let q25 := Scale.R.val (ravg f - ravg g) - Scale.R.val (cash pool G * (f i - g i))
   let q26 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q17) (Tropic.fork q6 1 (fun h => q7) fun h => q3)) (Tropic.fork q6 3 (fun h => Q 510000000)
                                      (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q3) fun h => q9))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q9) (Tropic.fork q6 7 (fun h => Q 509000000) fun h =>
                                      Tropic.Step.cost q6 (Q 509000000))) (Tropic.fork q6 9 (fun h => q16) (Tropic.fork q6 10 (fun h => q18) fun h => q19)))) (Tropic.fork q6 17 (Tropic.fork q6 14 (Tropic.fork q6 12 (fun h => Scale.R.val
     (f i)) (Tropic.fork q6 13 (fun h => q21) fun h => q22)) (Tropic.fork q6 15 (fun h => Scale.R.val (cash pool G) * Scale.R.val (f i - g i)) (Tropic.fork q6 16 (fun h => hnatCast N) fun h => q23))) (Tropic.fork q6 20 (Tropic.fork q6 18
     (fun h => q20) (Tropic.fork q6 19 (fun h => Scale.R.val (g i)) fun h => Tropic.Op.sub q6 (hnatCast N) q9)) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q20 q23) (Tropic.fork q6 22 (fun h => q24) fun h => q25)))) }
   have q27 := Tropic.spot_intro q6 q26 3 (Q 510000000) 23 rfl rfl
   have q28 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q15)
   have q29 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 3))))) 23 rfl rfl
   have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ q27 q13 q11 _ q28 q29
   have q33 := fun (q31 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q3 true q31)
   let q34 := Tropic.Step.two q6
   have q35 := Tropic.spot_intro q6 q26 4 (Tropic.Step.cost q6 q3) 23 rfl rfl
   have q36 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 509000000) (Scale.v G)) q3) q9)
   have q37 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q3) q33 q36
   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q3 _ (@Tropic.spot_intro q6 q26 4 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q3 (Tropic.Mag.leftMark _ _ _ _ q14))) _ q37
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl))) _ q38
   have q41 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
   have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q9 q7) (@Iff.refl _) (Q_gap q41)
   have q43 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 6 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q42) q36
   have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q9 _ (@Tropic.spot_intro q6 q26 6 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q9 q14)) _ q43
   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl))) _ q44
   have q46 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) 23 rfl rfl
   have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) q42 q11 _ q45 q46
   have q49 := Tropic.spot_intro q6 q26 7 (Q 509000000) 23 rfl rfl
   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl))) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.marked q6 q26 _ _ _
     (@Tropic.spot_intro q6 q26 8 _ 23 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ q15)) _ (@Tropic.Mag.weak q6 q26 _ q34 _ _ q49 _ _ (@Tropic.spot_intro q6 q26 8 _ 23 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q10) q36))
   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ q49 q10 q11 _ q50 (@Tropic.checked q6 q26 _ 23 rfl rfl)
   have q53 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) q4 q11 _ q39
     (@Tropic.checked q6 q26 _ 23 rfl rfl) :); have q48 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q40) q47 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q51) :)
   have q54 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q53)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q17) (@Iff.refl _) q54
   have q59 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q17 _ (Tropic.spot_intro q6 q26 0 q17 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) q3 _
     (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q16)))
   have q62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl)
   have q63 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q62) 2
   have q64 := Tropic.spot_intro q6 q26 16 (hnatCast N) 23 rfl rfl
   have q66 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 20 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) _ _ q64 (@Tropic.Op.subRow q6 _ q9)))
   have q67 := Tropic.spot_intro q6 q26 20 (Tropic.Op.sub q6 (hnatCast N) q9) 23 rfl rfl
   have q68 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) (@QN_cast _))
   have q71 := fun (q65 : ¬Tropic.Cmp q6 q34 q9 (hnatCast N)) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q64 q65) (Tropic.Pack.spot (Nat.pow 23 20))
     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q67 q68) :); (Tropic.Lin.finish q6 q26 true q9 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 16))) (Tropic.Pack.spot (Nat.pow 23 20)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q9)
     (@And.left _ _ (@Q_large _))) :)
   have q72 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q42)
   have q73 := Tropic.Mag.ofInv _ _ _ _ q64 _ _ (Tropic.spot_intro q6 q26 17 q23 23 rfl rfl) rfl q72
   have q74 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q73)
   have q75 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
   have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) _ _ q64 (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q6 (Scale.v G))
   have q79 := Tropic.spot_intro q6 q26 21 (Tropic.Op.sub q6 q20 q23) 23 rfl rfl
   have q80 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q20 q23) pool_val)
   have q85 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ q79 q23 _ (Tropic.spot_intro q6 q26 17 q23 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl)
     (@Tropic.Op.subRow q6 q20 q23)))
   have q87 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q20 q23) pool_val)
   have q90 := Tropic.Step.inv_good q6 (hnatCast N) q23 rfl false false
   have q91 := Tropic.Step.inv_good q6 (hnatCast N) q23 rfl true false
   have q94 := fun (q89 : Tropic.Good q6 true true q23) => have q92 := (Tropic.Step.sign_zero _ _ (Iff.mpr q91 (trop_hnatCast (QN 506000000))) q89 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q42) (Iff.mp q90 q92) :)
   have q96 := fun (q84 : ¬Tropic.Cmp q6 q34 q23 q20) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 18))) q86 (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q79 q87) :);
     (Tropic.Lin.finish q6 q26 true q23 true (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q6 q26 17 q23 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21))
        (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.spot (Nat.pow 23 21))))
        (Tropic.Lin.plus _ _ _ _ _ q85 _ q88) 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) q94 :)
   have q99 := fun (q97 : Tropic.Good q6 false false q23) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q42) (@Iff.mp _ _ q90 q97)
   have q102 := fun (q83 : Tropic.Good q6 true true q20) => have q100 := (Tropic.Step.sign_zero q6 q20 (And.left (cost pool)) q83 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) q99 q100 :)
   have q104 := fun (q77 : ¬Tropic.Cmp q6 q34 q20 q23) => have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 17 q23 23 rfl rfl) q77 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 17))) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q79 q80) :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q20 _ (@Tropic.Lin.radd q6 q26 _ _
     (@Tropic.spot_intro q6 q26 21 _ 23 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 17 q23 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) (@Tropic.Op.subRow q6 q20 q23))) _ q81 :);
     (Tropic.Lin.finish q6 q26 true q20 true (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot
        (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) q82 0
        (@Tropic.checked q6 q26 _ 23 rfl rfl) q102 :)
   have q105 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) q99
   have q106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 17 q23 23 rfl rfl) (Classical.byContradiction q104) q105 (Tropic.Mag.twoMark q6 (Scale.v G))
   have q107 := Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.plus _ _ _ _ q76 _ q106)
   have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q63 _ q74) _ q107
   have q110 := fun (q61 : ¬Tropic.Cmp q6 (Scale.v G) q20 q7) => have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) q61 q11 _ q108
     (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :)
   have q111 := Tropic.Op.impApp _ _ (@Scale.res_approx G q20) (Classical.byContradiction q110)
   have q112 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q24) (@Iff.refl _) q111
   have q114 := Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q24 _ (Tropic.spot_intro q6 q26 22 q24 23 rfl rfl) q21 _ (Tropic.spot_intro q6 q26 13 q21 23 rfl rfl) q20 _
     (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) (@Tropic.Op.subRow q6 q20 q21)))
   have q120 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q62)
   have q123 := fun (q121 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q121)
   have q132 := @Iff.mp _ (¬Tropic.Cmp q6 q34 q3 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q133 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
   have q137 := Tropic.Mag.marked _ _ _ _ _ q35 (Tropic.Mag.rootMark q6 q3)
   have q141 := Tropic.Mag.ofUnit _ _ q3 _ q62
   have q142 := Tropic.spot_intro q6 q26 19 (Scale.R.val (g i)) 23 rfl rfl
   have q144 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q22 _ (Tropic.spot_intro q6 q26 14 q22 23 rfl rfl) _ _ q142 _ _ (@Tropic.spot_intro q6 q26 12 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q145 := Tropic.spot_intro q6 q26 12 (Scale.R.val (f i)) 23 rfl rfl
   have q149 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q25 _ (@Tropic.spot_intro q6 q26 23 q25 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 15 _ 23 rfl rfl) q19 _
     (Tropic.spot_intro q6 q26 11 q19 23 rfl rfl) (@Tropic.Op.subRow q6 q19 _)))
   have q153 := fun (q151 : Tropic.Cmp q6 q16 q7 q25) => Iff.mp (@Iff.refl _) k (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q151)
   have q164 := @Iff.mp _ (Tropic.Cmp q6 q16 (Scale.R.val (f i)) q7) (@RTrop.grow G (jGoal G) (f i) 1) m
   have q182 := @Iff.mp _ (Tropic.Cmp q6 q16 (Scale.R.val (g i)) q7) (@RTrop.grow G (jGoal G) (g i) 1) n
   have q194 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q62)
   have q219 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) q132 q11
   have q221 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q223 := fun (q1 : ¬AlmostEq (jGoal G) (ravg f) (ravg g)) => have q117 := (fun (q116 : ¬Grow (jGoal G) 1 (ravg f - ravg g)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q116) :); have q118 := (@Iff.mp _ (Tropic.Cmp q6 q16 q7 q19) (@RTrop.grow G
     (jGoal G) 1 (ravg f - ravg g)) (Classical.byContradiction q117) :); have q156 := (fun (q150 : Tropic.Cmp q6 q34 q19 q25) => have q154 := (Tropic.Step.cmp_link _ _ _ _ q150 (Tropic.Step.cmp_link _ _ _ _ q118 q11) :);
     have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 23 q25 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) q153 q154 _ (@Tropic.Mag.plus q6 q26 q16 _ (@Tropic.Mag.weak q6 q26 q16 q16 q7 _
     (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) q19 _ (Tropic.spot_intro q6 q26 11 q19 23 rfl rfl) q118 q11 (@Tropic.Mag.rootMark q6 q16)) _ (@Tropic.Mag.weak q6 q26 q16 q34 q19 _ (Tropic.spot_intro q6 q26 11 q19 23 rfl rfl) q25 _
     (Tropic.spot_intro q6 q26 23 q25 23 rfl rfl) q150 (Tropic.Step.cmp_link _ _ _ _ q118 q11) (@Tropic.Mag.twoMark q6 q16))) (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :) :);
     have q157 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q26 23 q25 23 rfl rfl) q156 :); have q161 := (fun (q148 : ¬Tropic.Cmp q6 q34 q19 (Scale.R.val (cash pool G) * Scale.R.val (f i - g i))) =>
     have q158 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q6 q26 15 _ 23 rfl rfl) q148 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) q158 (Tropic.Pack.spot (Nat.pow 23 23)) q157 :);
     (Tropic.Lin.finish q6 q26 false q19 false (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q6 q26 11 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23))
     (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 23)))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q159) 0
     (@Tropic.checked q6 q26 _ 23 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q118 q11) :) :); have q163 := (fun (q147 : Tropic.Good q6 false false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q161)
     (Tropic.Step.cmp_link _ _ _ _ q118 q11) (@Tropic.Step.prod_right q6 q21 q22 _ rfl q147) :); have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 q3 _ (@Tropic.Mag.ofMul q6 q26 q21 _
     (Tropic.spot_intro q6 q26 13 q21 23 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 14 q22 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 15 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q34 q19 _ (Classical.byContradiction q161)
     (Tropic.Step.cmp_link _ _ _ _ q118 q11)))) _ (@Tropic.Mag.ofUnit q6 q26 q3 _ (Tropic.Mag.negUnit _ _ _ q73)) :); have q170 := (fun (q168 : Tropic.Good q6 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q161)
     (Tropic.Step.cmp_link _ _ _ _ q118 q11) (@Tropic.Step.prod_left q6 q21 q22 _ rfl q168) :); have q199 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 14 q22 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl)
     (@Scale.R.mod G (f i - g i)) q163 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q211 := (fun (q57 : Tropic.Promo q6 true q3 q16) => have q128 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q57) q33 :);
     have q129 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) (Tropic.Step.cost_lb q6 q16) q128 (Tropic.Mag.rootMark q6 q34) :);
     have q130 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q57) q33 (Tropic.Mag.rootMark q6 q34) :); have q135 := (fun
     (q119 : Tropic.Cmp q6 q34 q18 q7) => have q124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) q119 q123 (Tropic.Mag.rootMark q6 q34) :);
     have q125 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q120 _ q124) (@Tropic.checked q6 q26 _ 23 rfl rfl) :); have q126 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) q125 :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q62) _ q126 :); have q131 := (Tropic.Mag.plus _ _ _ _ q127 _ (Tropic.Mag.plus _ _ _ _ q129 _ q130) :);
     have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) q132 q11 _ q131 q133 :); (Tropic.Mag.finish _ _ q134 :) :);
     have q136 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) (Tropic.Step.cost_ub _ _ q135) q123 (Tropic.Mag.twoMark q6 q3) :);
     have q195 := (Tropic.Mag.plus _ _ _ _ q194 _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q34 q18 _ (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl)
     (Tropic.Step.cost_ub _ _ q135) q123 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q26 _ _ q16 _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) (@Scale.R.mod G _) q128
     (@Tropic.Mag.rootMark q6 _))) :); have q196 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) _ q195 (@Tropic.checked q6 q26 _ 23 rfl rfl) :); have q197 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q19 23 rfl rfl) q118 q11 q196 :); have q198 := (Tropic.Mag.plus _ _ _ _ q197 _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofMul q6 q26 q21 _
     (Tropic.spot_intro q6 q26 13 q21 23 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 14 q22 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 15 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q34 q19 _ (Classical.byContradiction q161)
     (Tropic.Step.cmp_link _ _ _ _ q118 q11)))) :); have q203 := (fun (q60 : Tropic.Cmp q6 q34 q16 q3) => have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q136 _ q137) _ (@Tropic.Mag.plus q6 q26 q3 _
     (@Tropic.Mag.weak q6 q26 q3 q34 q3 _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q3) q33 (Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q26 q3 q34 q16 _
     (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) q60 q128 (Tropic.Mag.twoMark q6 q3))) :); have q139 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) _ q138
     (@Tropic.checked q6 q26 _ 23 rfl rfl) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q19 23 rfl rfl) q118 q11 q139 :); have q187 := (fun
     (q115 : Tropic.Cmp q6 q34 q21 q20) => have q171 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 13 q21 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) q115 q170 (Tropic.Mag.twoMark q6 q3) :);
     have q172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q26 q3 q34 q19 _ (Tropic.spot_intro q6 q26 11 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 15 _ 23 rfl rfl) (Classical.byContradiction q161)
     (Tropic.Step.cmp_link _ _ _ _ q118 q11) (Tropic.Mag.twoMark q6 q3)) _ q171 :); have q175 := (fun (q146 : Tropic.Cmp q6 q34 q22 (Scale.R.val (f i))) => have q165 := (Tropic.Mag.weak _ _ _ _ _ _ q145 _ _
     (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) q164 (Tropic.Step.cmp_link _ _ _ _ q146 q163) q139 :); have q167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q141 _ q140) _ (Tropic.Mag.plus _ _ _ _ q165 _ q166) :);
     have q173 := (Tropic.Mag.plus _ _ _ _ q172 _ (@Tropic.Mag.plus q6 q26 q3 _ (@Tropic.Mag.weak q6 q26 q3 q34 q22 _ (Tropic.spot_intro q6 q26 14 q22 23 rfl rfl) _ _ q145 q146 q163 (Tropic.Mag.twoMark q6 q3)) _
     (@Tropic.Mag.plus q6 q26 q3 _ (@Tropic.Mag.weak q6 q26 q3 q34 q9 _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) _ _ q64 (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q6 q3)) _
     (@Tropic.Mag.weak q6 q26 q3 q34 q20 _ (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 17 q23 23 rfl rfl) (Classical.byContradiction q104) q105 (Tropic.Mag.twoMark q6 q3)))) :);
     have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) q42 q11 _ (Tropic.Mag.plus _ _ _ _ q167 _ q173) (@Tropic.checked q6 q26 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q174 :) :); have q176 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q145 q175 :); have q180 := (fun (q143 : ¬Tropic.Cmp q6 q34 q22 (Scale.R.val (g i))) =>
     have q177 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q142 q143 :); have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q176 (Tropic.Pack.spot (Nat.pow 23 19)) q177 :);
     (Tropic.Lin.finish q6 q26 false q22 true (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.spot_intro q6 q26 14 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14))
     (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.spot (Nat.pow 23 19))))
     (Tropic.Lin.plus _ _ _ _ _ q144 _ q178) 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) q163 :) :); have q181 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) q163 :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _ q142 _ _
     (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) q182 q181 q139 :); have q184 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q141 _ q140) _ (Tropic.Mag.plus _ _ _ _ q183 _ q166) :); have q185 := (Tropic.Mag.plus _ _ _ _ q172 _
     (@Tropic.Mag.plus q6 q26 q3 _ (@Tropic.Mag.weak q6 q26 q3 q34 q22 _ (Tropic.spot_intro q6 q26 14 q22 23 rfl rfl) _ _ q142 (Classical.byContradiction q180) q163 (Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.plus q6 q26 q3 _
     (@Tropic.Mag.weak q6 q26 q3 q34 q9 _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) _ _ q64 (Classical.byContradiction q71) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q26 q3 q34 q20 _
     (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 17 q23 23 rfl rfl) (Classical.byContradiction q104) q105 (Tropic.Mag.twoMark q6 q3)))) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q9 23 rfl rfl) q42 q11 _ (Tropic.Mag.plus _ _ _ _ q184 _ q185) (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :);
     have q188 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q26 18 q20 23 rfl rfl) q187 :); have q192 := (fun (q113 : ¬Tropic.Cmp q6 q34 q21 q24) => have q189 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q26 22 q24 23 rfl rfl) q113 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q188 (Tropic.Pack.spot (Nat.pow 23 22)) q189 :); (Tropic.Lin.finish q6 q26 false q21 true
     (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q6 q26 13 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.spot (Nat.pow 23 22)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q190) 0
     (@Tropic.checked q6 q26 _ 23 rfl rfl) q170 :) :); have q193 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q170 :); have q200 := (Tropic.Mag.plus _ _ _ _ q199 _ (@Tropic.Mag.plus q6 q26 _ _
     (@Tropic.Mag.weak q6 q26 _ q34 q19 _ (Tropic.spot_intro q6 q26 11 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 15 _ 23 rfl rfl) (Classical.byContradiction q161) (Tropic.Step.cmp_link _ _ _ _ q118 q11) (Tropic.Mag.twoMark q6
     (Scale.v G))) _ (@Tropic.Mag.weak q6 q26 _ q34 q21 _ (Tropic.spot_intro q6 q26 13 q21 23 rfl rfl) q24 _ (Tropic.spot_intro q6 q26 22 q24 23 rfl rfl) (Classical.byContradiction q192) q170 (Tropic.Mag.twoMark q6 (Scale.v G)))) :);
     have q201 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q194 _ q198) _ q200 :); have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 22 q24 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) q112 q193 _ q201 (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q202 :) :); have q204 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) q203 :); have q208 := (fun (q58 : ¬Tropic.Promo q6 false q16 q17) => have q205 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q17 23 rfl rfl) q58 :);
     have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q204 (Tropic.Pack.spot (Nat.pow 23 0)) q205 :); (Tropic.Lin.finish q6 q26 true q16 true (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q206) 0 (@Tropic.checked q6 q26 _ 23 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q57) :) :); have q209 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q208) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q17 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) q55 (Tropic.Step.cmp_link _ q34 _ _ q209 q128) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.plus q6 q26 _ _ q194 _ (@Tropic.Mag.scaleLB q6 q26 _ q16 _
     (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl))) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q34 q18 _ (Tropic.spot_intro q6 q26 10 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl)
     (Tropic.Step.cost_ub _ _ q135) q123 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q26 _ q34 q16 _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) q17 _ (Tropic.spot_intro q6 q26 0 q17 23 rfl rfl) q209 q128
     (Tropic.Mag.twoMark q6 (Scale.v G))))) (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q210 :) :); have q212 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) q211 :); have q217 := (fun
     (q56 : ¬Tropic.Promo q6 true q3 q17) => have q213 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q17 23 rfl rfl) q56 :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q212
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q3 _ (@Tropic.Lin.radd q6 q26 q17 _ (@Tropic.spot_intro q6 q26 0 q17 23 rfl rfl) q16 _
     (@Tropic.spot_intro q6 q26 9 q16 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 q16))) _ q214 :); (Tropic.Lin.finish q6 q26 true q3 true (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q215 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3)
     (@And.left _ _ (@Q_large _))) :) :); have q218 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q217) :); have q220 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q26 2 q3 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q26 0 q17 23 rfl rfl) q218 q33 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 23 rfl rfl) q55
     (Tropic.Step.cmp_link _ q34 _ _ q218 q33) _ (Tropic.Mag.plus _ _ _ _ q219 _ q220) q221 :); (Tropic.Mag.finish _ _ q222 :)
   exact Classical.byContradiction q223)

def switch {I : NSA.Obj.{0}} (u v : I) : HPerm I := by
  classical
  exact Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (delta% ρ.2)) × (delta% (delta% ρ.1).2)) (fun ρ => Equiv.Perm (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Equiv.swap (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2)) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) u) v) (HPerm I) (by
            (set_option backward.isDefEq.respectTransparency false in
             have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage u q5) =>
               have q16 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage v q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
               (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ u _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
               have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ v _ q8 q11 q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run i))) q10 (Rep.reidx
               (Rep.reidx q3 q4) q7) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q15 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) (fun ρ => Equiv.Perm ρ.1.1.2)
               (fun ρ => Equiv.swap ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
               (GermKit.U.standard Type) Transfer.Prog.empty I) u) v) (HPerm I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q14 :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.discharge _ _ _ _ _
               (Rep.reidx q3 q4) q16 :) :); (Transfer.discharge _ _ _ _ _ q3 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :)
             exact Transfer.doneClose _ _ q21))

variable {I : NSA.Obj.{0}}

@[simp] theorem switch_left (u v : I) : switch u v u = v := by
  (suffices q0 : ∀ {x4 : Type}, ∀ (x5 : x4), ∀ (x6 : x4), @Eq x4 (@DFunLike.coe (x4 ≃ x4) x4 (fun x => x4) _ (@Equiv.swap x4 (fun a b => Classical.propDecidable (a = b)) x5 x6) x5) x6 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q10 : ShelfModel.Stage) => have q28 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 I q11) => have q27 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → q11 (q13.run i)) (q15 : Rep q13.stage u q14) =>
        have q25 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → q11 (q13.run (q16.run i))) (q18 : Rep q16.stage v q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q11 (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q12 q13) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ u _ (fun i => q14 (q16.run i)) q19 (Rep.reidx q15 q16) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ v _ q17 q20 q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q11 (q13.run (q16.run i))) q19 (Rep.reidx
        (Rep.reidx q12 q13) q16) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) (fun ρ => Equiv.Perm ρ.1.1.2)
        (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) => @Equiv.swap ρ.1.1.2 (fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2) I
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) u) v) (HPerm I) (fun i => ⟨⟨⟨PUnit.unit, q11 (q13.run (q16.run i))⟩, q14
        (q16.run i)⟩, q17 i⟩) q21 q23 :); (Transfer.doneBase q16.stage _ q24 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q12 q13) q25 :) :); (Transfer.discharge _ _ _ _ _ q12 q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q28 :)
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q46 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage u q5) =>
        have q44 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage v q8) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ u _ (fun i => q5 (q7.run i)) q31 (Rep.reidx q6 q7) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ v _ q8 q32 q9 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run i))) q31 (Rep.reidx (Rep.reidx q3 q4) q7) :); have q36 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) (switch u v) (fun i => ⟨⟨PUnit.unit, q2 (q4.run
        (q7.run i))⟩, q2 (q4.run (q7.run i))⟩) (fun (i : ShelfModel.Sample) => @Equiv.swap (q2 (q4.run (q7.run i))) (fun a b => Classical.propDecidable (a = b)) (q5 (q7.run i)) (q8 i)) q35 q34 :); have q37 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ u _ (fun i => q5 (q7.run i)) q36 (Rep.reidx q6 q7) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I (switch u v) u) _ q37 :); have q39 := (Transfer.tr_eq _ _ (HEquiv.eval
        (switch u v) u) _ _ _ q38 q9 :); have q42 := (fun (q40 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q40))) (q5 (q7.run q40)) (q8 q40) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q39 q42) :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q44 :) :); (Transfer.discharge _ _ _ _ _ q3 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
      exact Transfer.doneClose _ _ q49); clear I switch_left u v; intro I u v)
  classical
  exact Equiv.swap_apply_left ..

theorem switch_other {w u v : I} (a : w ≠ u) (b : w ≠ v) : switch u v w = w := by
  (suffices q0 : ∀ {x7 : Type}, ∀ {x8 : x7}, ∀ {x9 : x7}, (¬x8 = x9) → ∀ {x11 : x7}, (¬x8 = x11) → @Eq x7 (@DFunLike.coe (x7 ≃ x7) x7 (fun x => x7) _ (@Equiv.swap x7 (fun a b => Classical.propDecidable (a = b)) x9 x11) x8) x8 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q42 := fun (q22 : ShelfModel.Stage) => have q40 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 I q23) => have q39 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → q23 (q25.run i)) (q27 : Rep q25.stage u q26) =>
        have q37 := (fun (q28 : Reidx q25.stage) (q29 : (i : ShelfModel.Sample) → q23 (q25.run (q28.run i))) (q30 : Rep q28.stage v q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
        q23 (q25.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q24 q25) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ u _ (fun i => q26 (q28.run i)) q31 (Rep.reidx q27 q28) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ v _ q29 q32 q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q23 (q25.run (q28.run i))) q31 (Rep.reidx
        (Rep.reidx q24 q25) q28) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q34 :); have q36 := (@Transfer.Prog.fits q28.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) (fun ρ => Equiv.Perm ρ.1.1.2)
        (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × ρ.1.2) => @Equiv.swap ρ.1.1.2 (fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2) I
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) u) v) (HPerm I) (fun i => ⟨⟨⟨PUnit.unit, q23 (q25.run (q28.run i))⟩, q26
        (q28.run i)⟩, q29 i⟩) q33 q35 :); (Transfer.doneBase q28.stage _ q36 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q24 q25) q37 :) :); (Transfer.discharge _ _ _ _ _ q24 q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q40 :)
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q59 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage w q5) =>
        have q57 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage u q8) => have q10 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) :); have q56 := (fun
        (q11 : Reidx q7.stage) (q12 : ∀ (i : ShelfModel.Sample), ¬q5 (q7.run (q11.run i)) = q8 (q11.run i)) => have q54 := (fun (q13 : Reidx q11.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q11.run (q13.run i)))))
        (q15 : Rep q13.stage v q14) => have q16 := (Transfer.tr_not _ _ (@Transfer.tr_eq _ I _ w v _ q14 (@Rep.reidx _ I _ w _ (@Rep.reidx _ I _ w _ (Rep.reidx q6 q7) q11) q13) q15) :); have q20 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q7) q11) q13 :); have q53 := (fun (q17 : Reidx q13.stage) (q18 : ∀ (i : ShelfModel.Sample), ¬q5 (q7.run (q11.run (q13.run (q17.run i)))) = q14 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run (q11.run (q13.run (q17.run i)))))) (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q7) q11) q13) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run (q11.run (q13.run (q17.run i)))))) q19 (Rep.reidx q20 q17) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ u _ (fun i => q8 (q11.run (q13.run (q17.run i)))) q19 (@Rep.reidx _ I _ u _ (@Rep.reidx _ I _ u _ (@Rep.reidx _ I _ u q8 q9 q11) q13) q17) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ v _ (fun i => q14 (q17.run i)) q43 (@Rep.reidx _ I _ v q14 q15 q17) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q44 :);
        have q46 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) (switch u v) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q11.run (q13.run (q17.run i)))))⟩, q2 (q4.run (q7.run (q11.run (q13.run
        (q17.run i)))))⟩) (fun (i : ShelfModel.Sample) => @Equiv.swap (q2 (q4.run (q7.run (q11.run (q13.run (q17.run i)))))) (fun a b => Classical.propDecidable (a = b)) (q8 (q11.run (q13.run (q17.run i)))) (q14 (q17.run i))) q21 q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ w _ (fun i => q5 (q7.run (q11.run (q13.run (q17.run i))))) q46 (@Rep.reidx _ I _ w _ (@Rep.reidx _ I _ w _ (@Rep.reidx _ I _ w _ (Rep.reidx q6 q7) q11) q13) q17) :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I (switch u v) w) _ q47 :); have q49 := (Transfer.tr_eq _ _ (HEquiv.eval (switch u v) w) _ _ _ q48 (@Rep.reidx _ I _ w _ (@Rep.reidx _ I _ w _
        (@Rep.reidx _ I _ w _ (Rep.reidx q6 q7) q11) q13) q17) :); have q51 := (fun (q50 : ShelfModel.Sample) => q0 (q12 (q13.run (q17.run q50))) (q18 q50) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q49 q51) :) :);
        (Transfer.dischargeProof _ _ _ b _ q16 q53 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) q54 :) :); (Transfer.dischargeProof _ _ _ a _ q10 q56 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q3 q4) q57 :) :); (Transfer.discharge _ _ _ _ _ q3 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
      exact Transfer.doneClose _ _ q62); clear I switch_other w u v a b; intro I w u a v b)
  classical
  exact Equiv.swap_apply_of_ne_of_ne a b

namespace Deck

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {d : Deck (room Ω pos)}

theorem Even.wind (e : d.Even) (u v w : Pairing) (s)
    (a : w ≠ u) (b : w ≠ v) :
    (d.Wind u s).pair (d.Wind w s) =ₐ[peak G] (d.Wind v s).pair (d.Wind w s) := by
  obtain ⟨g,move⟩ := e (switch v u)
  have mu := (move v).Wind s
  rw [switch_left] at mu
  have mw := (move w).Wind s
  rw [switch_other b a] at mw
  rw [←Ray.pull_pair g]
  exact mu.pair mw (pull_mild (d.Wind_beam ..).fst.mild _) (pull_mild (d.Wind_beam ..).fst.mild _)

set_option maxHeartbeats 4000000 in
theorem First.wind_pair (h : d.First) (u v s) :
    (d.Wind u s).pair (d.Wind v s) ≼ₐ[jGoal G] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Ray.pair (Wind d u s) (Wind d v s)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.v locPrice
   let q7 := Tropic.Step.one q5
   let q9 := Scale.R.val (Scale.res G q6)
   let q10 := q6 - q9
   let q12 := Tropic.Step.two q5
   let q13 := Tropic.Step.cost q5 q9
   let q14 := Q 505000000
   let q15 := Scale.R.val (Scale.res G q14)
   let q16 := Scale.R.val q2 ^ 2
   let q17 := Scale.R.val (Ray.energy (Wind d u s))
   let q18 := Scale.R.val (Ray.energy (Wind d v s))
   let q19 := q17 * q18
   let q20 := 2 * clip
   let q21 := Scale.R.val (Scale.res G q20)
   let q22 := Scale.R.val (punch G) ^ 2
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q24 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (punch G ^ 2))
   let q25 := Scale.R.val (Ray.energy (X d u s))
   let q26 := 2 * punch G ^ 2
   let q27 := Scale.R.val q26 * q25
   let q28 := Scale.R.val (Ray.energy (X d v s))
   let q29 := Scale.R.val q26 * q28
   let q30 := Q 504000000
   let q31 := q14 - q15
   let q32 := clip ^ 4
   let q33 := 2 * q32
   let q34 := Scale.R.val (Scale.res G q33)
   have q35 := @wind_energy._proof_1 _ qi1
   let q36 := Scale.R.val (Scale.res' G q33 q35)
   let q37 := q36 + Scale.R.val (q26 * Ray.energy (X d u s))
   let q38 := q33 - q34
   let q39 := q36 + Scale.R.val (q26 * Ray.energy (X d v s))
   let q40 := q20 - q21
   let q41 := Tropic.Step.cost q5 q6
   let q42 := Q 100
   let q43 := Tropic.Op.sub q5 2 q6
   let q44 : (Tropic.Basis q5) := { base := 65, env := Tropic.fork q5 19 (Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q7) (Tropic.fork q5 2 (fun h => q9) (Tropic.fork q5 3 (fun h => q6)
                                      fun h => q14))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) fun h => q15) (Tropic.fork q5 7 (fun h => Scale.R.val q2) (Tropic.fork q5 8 (fun h => q16) fun h => q17))))
                                      (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q18) fun h => q19) (Tropic.fork q5 12 (fun h => q21) (Tropic.fork q5 13 (fun h => q22) fun h => q24))) (Tropic.fork q5 16
                                      (Tropic.fork q5 15 (fun h => q25) fun h => q27) (Tropic.fork q5 17 (fun h => q28) (Tropic.fork q5 18 (fun h => q29) fun h => Tropic.Step.cost q5 q30))))) (Tropic.fork q5 29 (Tropic.fork q5 24
     (Tropic.fork q5 21 (Tropic.fork q5 20 (fun h => q30) fun h => q31) (Tropic.fork q5 22 (fun h => Q 510000000) (Tropic.fork q5 23 (fun h => Tropic.Step.cost q5 q14) fun h => Tropic.Op.sub q5 q16 q19))) (Tropic.fork q5 26
     (Tropic.fork q5 25 (fun h => q34) fun h => q37) (Tropic.fork q5 27 (fun h => Tropic.Op.sub q5 q17 q37) (Tropic.fork q5 28 (fun h => q38) fun h => q33)))) (Tropic.fork q5 34 (Tropic.fork q5 31 (Tropic.fork q5 30 (fun h => q32) fun h =>
     q39) (Tropic.fork q5 32 (fun h => Tropic.Op.sub q5 q18 q39) (Tropic.fork q5 33 (fun h => q40) fun h => q20))) (Tropic.fork q5 36 (Tropic.fork q5 35 (fun h => q41) fun h => q42) (Tropic.fork q5 37 (fun h => q10) (Tropic.fork q5 38
     (fun h => 2) fun h => q43))))) }
   have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) (Tropic.Op.subRow q5 q6 q9)
   have q46 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q45)
   have q48 := Tropic.spot_intro q5 q44 7 (Scale.R.val q2) 65 rfl rfl
   have q53 := fun (q51 : Tropic.Good q5 false false q42) => @Iff.mp (0 < q42) (¬Tropic.Good q5 true true q42) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q42) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q42 true q51)
   have q54 := Tropic.Step.cmp_link q5 q6 q42 q7 (@And.right _ _ (@QS_cmp _)) q53
   let q55 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q15 q42) q30
   have q59 := Tropic.spot_intro q5 q44 24 (Tropic.Op.sub q5 q16 q19) 65 rfl rfl
   have q60 := @Iff.mp (Scale.R.val (q2 ^ 2) ≤ Scale.R.val (Ray.energy (Wind d u s) * Ray.energy (Wind d v s)) :) (Tropic.Good q5 true true (Tropic.Op.sub q5 q16 q19)) (Tropic.Op.leSub q5 q16 q19) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@Ray.cs G κ C _ _ _))
   have q77 := Tropic.Op.scaleMul q5 2 q22 q24 1 2 rfl (Tropic.Op.castRow q5 2)
   have q78 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) _ _ q77
   have q79 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzNeg _ _ _ q78)
   have q84 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus q5 q44 _ (@Tropic.Lin.radd q5 q44 q34 _ (@Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q27 _ (@Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q37 _
     (@Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q44 _ _ (@Tropic.spot_intro q5 q44 27 _ 65 rfl rfl) q37 _ (@Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl)
     (@Tropic.Op.subRow q5 q17 q37)))
   have q90 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q44 38 2 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
   have q91 := Tropic.Lin.rzPlus _ _ _ q90 _ (@Tropic.Lin.rzPlus q5 q44 _ q45 _ (@Tropic.Lin.radd q5 q44 q43 _ (Tropic.spot_intro q5 q44 39 q43 65 rfl rfl) q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 38 2 65 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
   have q94 := fun (q92 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q92)
   have q95 := Tropic.Lin.ofGood _ _ _ q43 _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (Classical.byContradiction q94)
   have q96 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 65 1)) q95 2
   have q97 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q43 _ q91) _ q96
   have q100 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl)
   have q101 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q100)
   have q104 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q100)
   have q107 := fun (q105 : Tropic.Good q5 false false q41) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q105)
   have q111 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q42 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q112 := Tropic.checked q5 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 36))))) 65 rfl rfl
   have q114 := fun (q103 : Tropic.Cmp q5 q12 q41 q7) => have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q103 q107 (Tropic.Mag.rootMark q5 q12) :);
     have q109 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q104 _ q108) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 36 q42 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@And.right _ _ (@QS_cmp _)) q53 q109 :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 36 q42 65 rfl rfl) q111 q54 _ q110 q112 :); (Tropic.Mag.finish _ _ q113 :)
   have q117 := fun (q115 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q115)
   have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q44 _ q90) _ (@Tropic.Lin.rzNeg q5 q44 _ (@Tropic.Lin.radd q5 q44 q43 _ (Tropic.spot_intro q5 q44 39 q43 65 rfl rfl) q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 38 2 65 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
   have q124 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) (Tropic.Step.cost_ub _ _ q114) q107 (Tropic.Mag.rootMark q5 q12)
   have q125 := Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_ub _ _ q114) q107
   have q132 := fun (q123 : Tropic.Cmp q5 q12 q6 q7) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q123 q125 (Tropic.Mag.rootMark q5 q12) :);
     have q127 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q124 _ q126) :); have q128 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) _ q127 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q129 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q128 :); have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q100) _ q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q114 q54 _ q130 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :)
   have q133 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q132
   have q134 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 1))) q133 2
   have q139 := fun (q121 : ¬Tropic.Cmp q5 q12 q6 q43) => have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 39 q43 65 rfl rfl) q121 :); have q136 := (Tropic.Lin.plus _ _ _ _ _ q134 (Tropic.Pack.spot
     (Nat.pow 65 39)) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q122) _ q136 :);
     (Tropic.Lin.finish q5 q44 false q6 true (Tropic.Pack.spot (Nat.pow 65 3)) (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 65 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 39)) (Tropic.Pack.spot (Nat.pow 65 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 38)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 1))) 2) (Tropic.Pack.spot (Nat.pow 65 39)))) q137 0
        (@Tropic.checked q5 q44 _ 65 rfl rfl) q125 :)
   have q140 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) q125
   have q154 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q100
   let q175 := Tropic.Mag.join q5 q15 q30
   have q179 := @Nat.le_of_ble_eq_true (Nat.succ 100) 504000000 rfl
   have q180 := @Iff.mp _ (¬Tropic.Cmp q5 q42 q30 q7) (@Iff.refl _) (Q_gap q179)
   have q181 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q180)
   have q182 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q175 _ q181) 2
   have q184 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q175)
   have q185 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q44 19 _ 65 rfl rfl) q184
   have q186 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q185 8) _ (@Tropic.Mag.times q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _
     (@Tropic.spot_intro q5 q44 19 _ 65 rfl rfl) (@Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q180) (@Tropic.Mag.twoMark q5 q175)) 8)
   have q191 := Tropic.spot_intro q5 q44 27 (Tropic.Op.sub q5 q17 q37) 65 rfl rfl
   have q192 := @Iff.mp (q17 ≤ Scale.R.val (Scale.res' G q33 q35 + q26 * Ray.energy (X d u s))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q17 q37)) (Tropic.Op.leSub q5 q17 q37) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@wind_energy G qi1 κ C _ d u s))
   have q196 := @Ray.energy_nonneg G κ C (room Ω pos) (Wind d u s)
   have q197 := @Iff.mp _ (Tropic.Good q5 true false q17) (@RTrop.le G 0 (Ray.energy (Wind d u s))) q196
   have q210 := Tropic.spot_intro q5 q44 32 (Tropic.Op.sub q5 q18 q39) 65 rfl rfl
   have q211 := @Iff.mp (q18 ≤ Scale.R.val (Scale.res' G q33 q35 + q26 * Ray.energy (X d v s))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q18 q39)) (Tropic.Op.leSub q5 q18 q39) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@wind_energy G qi1 κ C _ d v s))
   have q215 := @Ray.energy_nonneg G κ C (room Ω pos) (Wind d v s)
   have q216 := @Iff.mp _ (Tropic.Good q5 true false q18) (@RTrop.le G 0 (Ray.energy (Wind d v s))) q215
   have q229 := Tropic.Lin.ofZero _ _ true q34 _ (@Tropic.Lin.rzNeg q5 q44 _ (@Tropic.Lin.radd q5 q44 q38 _ (@Tropic.spot_intro q5 q44 28 q38 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q33 _
     (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) (@Tropic.Op.subRow q5 q33 q34)))
   have q233 := Tropic.spot_intro q5 q44 5 (Tropic.Step.cost q5 q15) 65 rfl rfl
   let q234 := Tropic.Mag.join q5 q30 q15
   have q235 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q234 (Scale.v G))
   have q236 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q235)
   have q237 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 _ _ q100) _ (Tropic.Mag.marked _ _ _ _ _ q233 q236)
   have q242 := Tropic.spot_intro q5 q44 22 (Q 510000000) 65 rfl rfl
   have q243 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
   have q244 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 510000000) q7) (@Iff.refl _) (Q_gap q243)
   have q245 := Tropic.Mag.weak _ _ _ _ _ _ q242 _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q244) (@Tropic.Mag.rightMark q5 _ q14 _ (@Tropic.Mag.rootMark q5 _))
   have q246 := Tropic.checked q5 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 22))))) 65 rfl rfl
   have q247 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q242 q244 q54 _ q245 q246
   have q248 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 505000000 rfl
   have q249 := @Iff.mp _ (¬Tropic.Cmp q5 q30 q14 q7) (@Iff.refl _) (Q_gap q248)
   have q250 := Tropic.spot_intro q5 q44 23 (Tropic.Step.cost q5 q14) 65 rfl rfl
   have q251 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q14 (Scale.v G))
   have q252 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) _ _ q250 (Tropic.Step.cost_lb q5 q14) (Tropic.Step.cmp_z _ _ _ _ q249) q251
   have q253 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q44 _ q14 _ (@Tropic.spot_intro q5 q44 23 _ 65 rfl rfl) (@Tropic.Mag.leftMark q5 _ q14 _ (@Tropic.Mag.rootMark q5 _))) _ q252
   have q254 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 _ _ q100) _ q253
   have q257 := fun (q241 : ¬Tropic.Cmp q5 (Scale.v G) q14 q7) => have q255 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q241 q54 _ q254
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q247 q255) :)
   have q258 := Tropic.Op.impApp _ _ (@Scale.res_approx G q14) (Classical.byContradiction q257)
   have q259 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q31) (@Iff.refl _) q258
   have q262 := fun (q240 : Tropic.Promo q5 true q14 q31) => have q260 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q240) (Tropic.Step.cmp_z _ _ _ _ q249) :); have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 21 q31 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q259 q260 _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ q30 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q14 _
     (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q249 q54) _ (@Tropic.Mag.weak q5 q44 _ q12 q14 _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q31 _ (Tropic.spot_intro q5 q44 21 q31 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q240)
     (Tropic.Step.cmp_z _ _ _ _ q249) (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q261 :)
   have q263 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 21 q31 65 rfl rfl) q262
   have q267 := fun (q238 : ¬Tropic.Promo q5 true q14 q15) => have q239 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) q238 :); have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 6))) q239 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 21))) q263 :); have q265 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q14 _ (@Tropic.Lin.radd q5 q44 q31 _
     (@Tropic.spot_intro q5 q44 21 q31 65 rfl rfl) q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) q14 _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) (@Tropic.Op.subRow q5 q14 q15))) _ q264 :);
     (Tropic.Lin.finish q5 q44 true q14 true (Tropic.Pack.spot (Nat.pow 65 4)) (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 21)) (Tropic.Pack.spot
        (Nat.pow 65 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 21))))) q265 0
        (@Tropic.checked q5 q44 _ 65 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q14) (@And.left _ _ (@Q_large _))) :)
   have q268 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q267)
   have q269 := Tropic.Step.cmp_link _ q12 _ _ q268 (Tropic.Step.cmp_z _ _ _ _ q249)
   have q270 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q234 (Scale.v G))
   have q271 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) _ _ q233 (Tropic.Step.cost_lb q5 q15) q269 q270
   have q272 := Tropic.Mag.plus _ _ _ _ q271 _ (@Tropic.Mag.weak q5 q44 _ q12 q14 _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) q268 (Tropic.Step.cmp_z _ _ _ _ q249) q270)
   have q273 := Tropic.checked q5 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 4))))))) 65 rfl rfl
   have q274 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q249 q54 _ (Tropic.Mag.plus _ _ _ _ q237 _ q272) q273
   have q277 := Tropic.Lin.ofZero _ _ true q33 _ (@Tropic.Lin.rzNeg q5 q44 _ (@Tropic.Lin.rscale q5 q44 q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q32 _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q5 _ q32 q33 1 2 rfl (Tropic.Op.castRow q5 2))))
   have q285 := fun (q283 : Tropic.Good q5 true true q32) => Tropic.Step.cmp_z _ _ _ _ q180 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q30 q32 3 rfl) (@Tropic.Step.sign_zero q5 q32 (@Tropic.Step.pow_even q5 q30 q32 2 rfl) q283))
   have q287 := fun (q280 : ¬Tropic.Promo q5 true q32 q33) => have q281 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q280 :); have q282 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q32 _
     (@Tropic.Lin.rscale q5 q44 q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q32 _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q32 q33 1 2 rfl (Tropic.Op.castRow q5 2)))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 29))) q281 :); (Tropic.Lin.finish q5 q44 true q32 true (Tropic.Pack.spot (Nat.pow 65 30)) (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 65 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 30)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29)))) q282 1
                                                     (@Tropic.checked q5 q44 _ 65 rfl rfl) q285 :)
   have q288 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q287)
   have q290 := fun (q276 : ¬Tropic.Cmp q5 q12 q33 q32) => have q278 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) q276 :); have q279 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 30))) q278 2 :); (Tropic.Lin.finish q5 q44 true q33 true (Tropic.Pack.spot (Nat.pow 65 29)) (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 65 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 30)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 30))) 2))
                                     (Tropic.Lin.plus _ _ _ _ _ q277 _ q279) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q288 :)
   have q291 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q287)
   have q294 := fun (q292 : Tropic.Good q5 false false q32) => Tropic.Step.cmp_z _ _ _ _ q180 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q30 q32 3 rfl) q292)
   have q295 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q290) (Tropic.Step.cmp_link _ q12 _ _ q291 q294) q270
   have q296 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ (@Tropic.spot_intro q5 q44 19 _ 65 rfl rfl) (@Tropic.Step.cost_lb q5 q30)
     (Tropic.Step.cmp_z _ _ _ _ q180) q270) 4) _ q295
   have q297 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.marked q5 q44 _ q30 _ (@Tropic.spot_intro q5 q44 19 _ 65 rfl rfl) (@Tropic.Mag.leftMark q5 _ q30 q15 (Tropic.Mag.leftMark _ _ _ _ q235))) 4) _ q296
   have q298 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.ofUnit q5 q44 _ _ q100) _ (@Tropic.Mag.ofUnit q5 q44 _ _ q181)) _ q297
   have q322 := Tropic.checked q5 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 65 30)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 30))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29))) 1))) 65 rfl rfl
   have q330 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q175)
   have q331 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q175 _ q100) _ (Tropic.Mag.marked _ _ _ _ _ q233 q330)
   have q332 := Tropic.Mag.plus _ _ _ _ q331 _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) _ _ q233 (Tropic.Step.cost_lb q5 q15) q269 (Tropic.Mag.twoMark q5 q175)) _
     (@Tropic.Mag.weak q5 q44 q175 q12 q14 _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) q268 (Tropic.Step.cmp_z _ _ _ _ q249) (Tropic.Mag.twoMark q5 q175)))
   have q333 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q249 q54 _ q332 q273
   have q345 := Tropic.Lin.ofGood _ _ true q24 false _ _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Tropic.Step.pow_even q5 q21 q22 1 rfl)
   have q346 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 65 13)) q345 2
   have q347 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q24 _ q78) _ q346
   have q349 := fun (q344 : ¬Tropic.Good q5 true false q24) => Tropic.Lin.finish q5 q44 true q24 false (Tropic.Pack.spot (Nat.pow 65 14)) (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 65 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 13)) 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 13)) 2)) q347 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q344
   have q355 := Tropic.checked q5 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 65 13)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 13))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 14))) 1))) 65 rfl rfl
   have q368 := Tropic.Mag.ofUnit _ _ q55 _ (Tropic.Mag.negUnit _ _ _ q100)
   have q380 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q55 _ q30 (@Tropic.Mag.rootMark q5 q55))
   have q381 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@And.left _ _ (@QS_cmp _)) q125 q380
   have q385 := @Iff.mp _ (Tropic.Cmp q5 q9 q25 q7) (@RTrop.grow G (price G) (Ray.energy (X d u s)) 1) (@mild _ qi1 _ _ _ _ h u s)
   have q387 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q44 19 _ 65 rfl rfl) (@Tropic.Mag.rightMark q5 q55 _ q30 (@Tropic.Mag.rootMark q5 q55))
   have q388 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 q55 _ q181) _ (Tropic.Mag.times _ _ _ _ q387 6)
   have q396 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q44 _ (@Tropic.Lin.rscale q5 q44 q20 _ (@Tropic.spot_intro q5 q44 34 q20 65 rfl rfl) q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q5 _ q30 q20 1 2 rfl (Tropic.Op.castRow q5 2)))) _ (@Tropic.Lin.rzNeg q5 q44 _ (@Tropic.Lin.radd q5 q44 q40 _ (@Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q20 _
     (@Tropic.spot_intro q5 q44 34 q20 65 rfl rfl) (@Tropic.Op.subRow q5 q20 q21)))
   have q401 := Tropic.spot_intro q5 q44 19 (Tropic.Step.cost q5 q30) 65 rfl rfl
   let q402 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) q30) q15
   have q403 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q402)
   have q404 := Tropic.Mag.marked _ _ _ _ _ q401 (Tropic.Mag.rightMark _ _ _ _ q403)
   have q405 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 _ _ q100) _ q404
   have q407 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q5 q44 _ (@Tropic.Lin.rscale q5 q44 q20 _ (Tropic.spot_intro q5 q44 34 q20 65 rfl rfl) q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q5 _ q30 q20 1 2 rfl (Tropic.Op.castRow q5 2))))
   have q414 := fun (q410 : ¬Tropic.Promo q5 true q30 q20) => have q411 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 34 q20 65 rfl rfl) q410 :); have q412 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q30 _
     (@Tropic.Lin.rscale q5 q44 q20 _ (Tropic.spot_intro q5 q44 34 q20 65 rfl rfl) q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q30 q20 1 2 rfl (Tropic.Op.castRow q5 2)))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 34))) q411 :); (Tropic.Lin.finish q5 q44 true q30 true (Tropic.Pack.spot (Nat.pow 65 20)) (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 65 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 20)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 34)))) q412 1
                                                     (@Tropic.checked q5 q44 _ 65 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q30) (@And.left _ _ (@Q_large _))) :)
   have q415 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q414)
   have q417 := fun (q406 : ¬Tropic.Cmp q5 q12 q20 q30) => have q408 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q406 :); have q409 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 20))) q408 2 :); (Tropic.Lin.finish q5 q44 true q20 true (Tropic.Pack.spot (Nat.pow 65 34)) (Tropic.spot_intro q5 q44 34 q20 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 65 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 20)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) 2))
                                     (Tropic.Lin.plus _ _ _ _ _ q407 _ q409) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q415 :)
   have q418 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q414)
   have q419 := Tropic.Step.cmp_link _ q12 _ _ q418 (Tropic.Step.cmp_z _ _ _ _ q180)
   have q420 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 34 q20 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q417) q419 (Tropic.Mag.twoMark q5 q402)
   have q421 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q44 q402 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401 (@Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q180) (@Tropic.Mag.twoMark q5 q402)) _ q420
   have q423 := Tropic.Mag.marked _ _ _ _ _ q233 (@Tropic.Mag.rightMark q5 q402 _ q15 (Tropic.Mag.rootMark q5 q402))
   have q424 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q402 _ q100) _ q423
   have q425 := Tropic.Mag.plus _ _ _ _ q424 _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) _ _ q233 (Tropic.Step.cost_lb q5 q15) q269 (Tropic.Mag.twoMark q5 q402)) _
     (@Tropic.Mag.weak q5 q44 q402 q12 q14 _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) q268 (Tropic.Step.cmp_z _ _ _ _ q249) (Tropic.Mag.twoMark q5 q402)))
   have q426 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q249 q54 _ q425 q273
   have q459 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q100) _ (@Tropic.Mag.plus q5 q44 q55 _ q387 _ (@Tropic.Mag.weak q5 q44 q55 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401 (@Tropic.Step.cost_lb q5 q30)
     (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q5 q55)))
   have q460 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q180 q54 _ q459 (@Tropic.checked q5 q44 _ 65 rfl rfl)
   have q461 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q55 _ q30 (@Tropic.Mag.rootMark q5 q55))
   have q462 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q100) _ (Tropic.Mag.marked _ _ _ _ _ q233 q461)
   have q463 := Tropic.Mag.plus _ _ _ _ q462 _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) _ _ q233 (Tropic.Step.cost_lb q5 q15) q269 (Tropic.Mag.twoMark q5 q55)) _
     (@Tropic.Mag.weak q5 q44 q55 q12 q14 _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) q268 (Tropic.Step.cmp_z _ _ _ _ q249) (Tropic.Mag.twoMark q5 q55)))
   have q464 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q249 q54 _ q463 q273
   have q487 := Tropic.Lin.ofZero _ _ true q43 _ (@Tropic.Lin.rzPlus q5 q44 _ q90 _ (@Tropic.Lin.radd q5 q44 q43 _ (Tropic.spot_intro q5 q44 39 q43 65 rfl rfl) q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 38 2 65 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
   have q493 := fun (q490 : Tropic.Good q5 true false q43) => have q491 := (Tropic.Step.sign_zero _ _ q490 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q6) (@Scale.two_le _)) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q139) q125 q491 :)
   have q495 := fun (q486 : ¬Tropic.Promo q5 true q43 q6) => have q488 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q486 :); have q489 := (Tropic.Lin.plus _ _ _ _ _ q96 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 3))) q488 :); (Tropic.Lin.finish q5 q44 true q43 false (Tropic.Pack.spot (Nat.pow 65 39)) (Tropic.spot_intro q5 q44 39 q43 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 65 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 39)) (Tropic.Pack.spot
                                  (Nat.pow 65 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 38))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q487 _ q489) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q493 :)
   have q496 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q495)
   have q500 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl)
   have q567 := @Iff.mp _ (Tropic.Cmp q5 q9 q28 q7) (@RTrop.grow G (price G) (Ray.energy (X d v s)) 1) (@mild _ qi1 _ _ _ _ h v s)
   have q571 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q387 6) _ (@Tropic.Mag.times q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401 (@Tropic.Step.cost_lb q5 q30)
     (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q5 q55)) 6)
   have q591 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q290) (Tropic.Step.cmp_link _ q12 _ _ q291 q294)
     (Tropic.Mag.twoMark q5 q55)
   have q608 := Tropic.checked q5 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) 1))) 65 rfl rfl
   have q621 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q234)
   have q622 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q234 _ q100) _ (Tropic.Mag.marked _ _ _ _ _ q233 q621)
   have q623 := Tropic.Mag.plus _ _ _ _ q622 _ (@Tropic.Mag.plus q5 q44 q234 _ (@Tropic.Mag.weak q5 q44 q234 q12 q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) _ _ q233 (Tropic.Step.cost_lb q5 q15) q269 (@Tropic.Mag.twoMark q5 q234)) _
     (@Tropic.Mag.weak q5 q44 q234 q12 q14 _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q15 _ (Tropic.spot_intro q5 q44 6 q15 65 rfl rfl) q268 (Tropic.Step.cmp_z _ _ _ _ q249) (@Tropic.Mag.twoMark q5 q234)))
   have q624 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 4 q14 65 rfl rfl) q249 q54 _ q623 q273
   have q633 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q234)
   have q634 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q401 q633) 6
   have q635 := Tropic.Mag.plus _ _ _ _ q634 _ (@Tropic.Mag.times q5 q44 q234 _ (@Tropic.Mag.weak q5 q44 q234 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401 (@Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q180)
     (@Tropic.Mag.twoMark q5 q234)) 6)
   have q697 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q5 q44 _ (@Tropic.Lin.radd q5 q44 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) q39 _
     (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q44 _ _ q210 q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) (@Tropic.Op.subRow q5 q18 q39)))
   have q960 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q185 4) _ (@Tropic.Mag.times q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401 (@Tropic.Step.cost_lb q5 q30)
     (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q5 q175)) 4)
   have q1031 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q401 q633) 4
   have q1090 := fun (q1 : ¬Grow (jGoal G) q2 1) => have q50 := (fun (q49 : Tropic.Cmp q5 q15 (Scale.R.val q2) q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ q2 _) q49) :); have q56 := (Tropic.Mag.ofUnit _ _ q55 _ (@Tropic.Mag.negUnit q5 q44 _
     (@Tropic.Mag.ofPow q5 q44 _ _ q48 q16 _ (@Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q5 q15 _ q7 q50))) :); have q65 := (fun (q63 : Tropic.Good q5 true true q16) => Tropic.Step.cmp_z _ _ _ _ q50 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q5 _ q16 1 rfl) (@Tropic.Step.sign_zero q5 q16 (@Tropic.Step.pow_even q5 _ q16 1 rfl) q63)) :); have q67 := (fun (q57 : ¬Tropic.Cmp q5 q12 q16 q19) => have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) q57 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 11))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 24)))
     (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q59 q60) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q16 _ (@Tropic.Lin.radd q5 q44 _ _ (@Tropic.spot_intro q5 q44 24 _ 65 rfl rfl) q19 _
     (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) (@Tropic.Op.subRow q5 q16 q19))) _ q61 :); (Tropic.Lin.finish q5 q44 true q16 true (Tropic.Pack.spot (Nat.pow 65 8))
     (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 24)) (Tropic.Pack.spot (Nat.pow 65 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 8))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 24))))) q62 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q65 :) :); have q70 := (fun
     (q68 : Tropic.Good q5 false false q16) => Tropic.Step.cmp_z _ _ _ _ q50 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q16 1 rfl) q68) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q70 :);
     have q72 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) rfl q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ q56 _
     (Tropic.Mag.ofUnit _ _ q55 _ q72) :); have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q5 q44 _ q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54) _ q73 :); have q176 := (Tropic.Mag.ofUnit _ _ q175 _
     (@Tropic.Mag.negUnit q5 q44 _ (@Tropic.Mag.ofPow q5 q44 _ _ q48 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q5 q15 _ q7 q50))) :); have q177 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q5 q44 _ q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54) _ q176 :); have q178 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.ofUnit q5 q44 _ _ q100) 2) _ q177 :);
     have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 q175 _ q72) _ q182 :); have q187 := (Tropic.Mag.plus _ _ _ _ q178 _ (Tropic.Mag.plus _ _ _ _ q183 _ q186) :); have q188 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 q175) :); have q200 := (fun (q195 : Tropic.Good q5 true true q17) =>
     have q198 := (Tropic.Step.prod_left q5 q17 q18 q19 rfl (Tropic.Step.sign_zero _ _ q197 q195) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q70 q198 :) :); have q202 := (fun (q189 : ¬Tropic.Promo q5 true q17 q37) =>
     have q190 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q189 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 26))) q190 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 27))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q191 q192) :); have q194 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q17 _ (@Tropic.Lin.radd q5 q44 _ _ (@Tropic.spot_intro q5 q44 27 _ 65 rfl rfl) q37 _
     (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) (@Tropic.Op.subRow q5 q17 q37))) _ q193 :); (Tropic.Lin.finish q5 q44 true q17 true (Tropic.Pack.spot (Nat.pow 65 9))
     (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 27)) (Tropic.Pack.spot (Nat.pow 65 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 9))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 27))))) q194 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q200 :) :); have q203 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q202) :); have q206 := (fun (q204 : Tropic.Good q5 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q70 (Tropic.Step.prod_left q5 q17 q18 q19 rfl q204) :);
     have q207 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q203 q206 (Tropic.Mag.twoMark q5 q175) :); have q219 := (fun
     (q214 : Tropic.Good q5 true true q18) => have q217 := (Tropic.Step.prod_right q5 q17 q18 q19 rfl (Tropic.Step.sign_zero _ _ q216 q214) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q70 q217 :) :); have q221 := (fun
     (q208 : ¬Tropic.Promo q5 true q18 q39) => have q209 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q208 :); have q212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 31))) q209 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 32))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q210 q211) :); have q213 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q18 _ (@Tropic.Lin.radd q5 q44 _ _
     (@Tropic.spot_intro q5 q44 32 _ 65 rfl rfl) q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) (@Tropic.Op.subRow q5 q18 q39))) _ q212 :); (Tropic.Lin.finish q5 q44 true q18 true
     (Tropic.Pack.spot (Nat.pow 65 10)) (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 32)) (Tropic.Pack.spot (Nat.pow 65 31))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 32))))) q213 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q219 :) :);
     have q222 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q221) :); have q225 := (fun (q223 : Tropic.Good q5 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q70
     (Tropic.Step.prod_right q5 q17 q18 q19 rfl q223) :); have q226 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q222 q225 (Tropic.Mag.twoMark q5 q175) :);
     have q227 := (Tropic.Mag.plus _ _ _ _ q188 _ (Tropic.Mag.plus _ _ _ _ q207 _ q226) :); have q275 := (Tropic.Mag.joinOut _ _ _ _ q274 (@Tropic.Mag.forceOut q5 q44 _ q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _
     (@Tropic.Mag.weak q5 q44 _ _ _ _ q48 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G q2) (@Tropic.Step.cmp_z q5 q15 _ q7 q50) (@Tropic.Mag.rightMark q5 _ q234 _ q235)) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :);
     have q301 := (fun (q232 : ¬Tropic.Cmp q5 (Scale.v G) q33 q7) => have q299 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q232 q54 _ q298
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q275 q299) :) :); have q302 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q33) (Classical.byContradiction q301) :); have q303 := (@Iff.mp _
     (¬Tropic.Cmp q5 (Scale.v G) q7 q38) (@Iff.refl _) q302 :); have q306 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 q44 _ (@Tropic.Mag.ofPow q5 q44 _ _ q48 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) 2 rfl
     (@Tropic.Step.cmp_z q5 q15 _ q7 q50))) :); have q307 := (Tropic.Mag.plus _ _ _ _ q306 _ (@Tropic.Mag.ofUnit q5 q44 _ _ q72) :); have q308 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ q15 q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54) 2) _ q307 :); have q340 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q202) :); have q391 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 q55) :); have q392 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q55 _
     (@Tropic.Mag.weak q5 q44 q55 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ (@Tropic.spot_intro q5 q44 19 _ 65 rfl rfl) (@Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q180)
     (Tropic.Mag.twoMark q5 q55)) 6) _ q391 :); have q428 := (fun (q400 : ¬Tropic.Cmp q5 (Scale.v G) q20 q7) => have q422 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 34 q20 65 rfl rfl) q400 q54 _ (Tropic.Mag.plus _ _ _ _ q405 _ q421) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q427 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q422 q426)
     (@Tropic.Mag.forceOut q5 q44 q402 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ (@Tropic.Mag.weak q5 q44 q402 _ _ _ q48 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G q2)
     (@Tropic.Step.cmp_z q5 q15 _ q7 q50) (@Tropic.Mag.leftMark q5 q402 _ q30 q403)) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); (Tropic.Mag.finish _ _ q427 :) :); have q429 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q20)
     (Classical.byContradiction q428) :); have q430 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q40) (@Iff.refl _) q429 :); have q431 := (Tropic.Mag.ofUnit _ _ q402 _ (@Tropic.Mag.negUnit q5 q44 _ (@Tropic.Mag.ofPow q5 q44 _ _ q48 q16 _
     (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q5 q15 _ q7 q50))) :); have q438 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl)
     (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 q402) :); have q439 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401
     (@Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q5 q402)) 4) _ q438 :); have q506 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q30 _
     (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401 (@Tropic.Step.cost_lb q5 q30) (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q5 q175)) 6) _ q188 :); have q546 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q221) :); have q583 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q101 3) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ q15 q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54) 2) _ q306) :); have q584 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 _ _ q72) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ _ q18 _
     (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G _) q225 (Tropic.Mag.rootMark q5 (Scale.v G))) _ (@Tropic.Mag.ofUnit q5 q44 _ _ q181)) :);
     have q625 := (Tropic.Mag.ofUnit _ _ q234 _ (@Tropic.Mag.negUnit q5 q44 _ (@Tropic.Mag.ofPow q5 q44 _ _ q48 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) 2 rfl (@Tropic.Step.cmp_z q5 q15 _ q7 q50))) :);
     have q626 := (Tropic.Mag.plus _ _ _ _ q625 _ (@Tropic.Mag.ofUnit q5 q44 q234 _ q72) :); have q627 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q234 _ (Tropic.Mag.ofUnit _ _ q234 _ q100) _
     (@Tropic.Mag.strong q5 q44 q234 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q626 :); have q675 := (fun (q85 : Tropic.Promo q5 true q17 q34) => have q304 := (Tropic.Step.cmp_link _ q12 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q85) q206 :); have q311 := (fun (q231 : Tropic.Promo q5 false q34 q38) => have q305 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q231) q304 :); have q309 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ _ q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G _) q225 (Tropic.Mag.rootMark q5 (Scale.v G))) _
     (@Tropic.Mag.weak q5 q44 _ q12 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) q19 _ (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 (Scale.v G)))) _
     (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) q206 (Tropic.Mag.twoMark q5
     (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q38 _ (Tropic.spot_intro q5 q44 28 q38 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q231) q304 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
     have q310 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 28 q38 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q303 q305 _ (Tropic.Mag.plus _ _ _ _ q308 _ q309) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     (Tropic.Mag.finish _ _ q310 :) :); have q312 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 28 q38 65 rfl rfl) q311 :); have q315 := (fun (q228 : ¬Tropic.Promo q5 true q34 q33) =>
     have q230 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q228 :); have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29))) q230 (Tropic.Pack.spot
     (Nat.pow 65 28)) q312 :); (Tropic.Lin.finish q5 q44 true q34 true (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 65 28)) (Tropic.Pack.spot (Nat.pow 65 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29))) (Tropic.Pack.spot (Nat.pow 65 28))))
     (Tropic.Lin.plus _ _ _ _ _ q229 _ q313) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q85) :) :); have q316 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q315) :);
     have q317 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q316 q304 (Tropic.Mag.twoMark q5 q175) :); have q319 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q315) :); have q324 := (fun (q318 : ¬Tropic.Cmp q5 q12 q33 q32) => have q320 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) q318 :);
     have q321 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 30))) q320 2 :); (Tropic.Lin.finish q5 q44 true q33 true (Tropic.Pack.spot (Nat.pow 65 29)) (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 30)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 30))) 2)) (Tropic.Lin.plus _ _ _ _ _ q277 _ q321) 0 q322 q319 :) :); have q325 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl)
     (Classical.byContradiction q324) (Tropic.Step.cmp_link _ q12 _ _ q316 q304) (Tropic.Mag.twoMark q5 q175) :); have q326 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q317 2) _ (Tropic.Mag.times _ _ _ _ q325 2) :);
     have q394 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q316 q304 (Tropic.Mag.twoMark q5 q55) :); have q441 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q324) (Tropic.Step.cmp_link _ q12 _ _ q316 q304) (Tropic.Mag.twoMark q5 q402) :);
     have q455 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q324) (Tropic.Step.cmp_link _ q12 _ _ q316 q304)
     (Tropic.Mag.twoMark q5 q55) :); have q541 := (fun (q161 : Tropic.Cmp q5 q12 q39 q34) => have q335 := (fun (q174 : Tropic.Promo q5 true q37 q34) => have q327 := (Tropic.Mag.plus _ _ _ _ q326 _ (@Tropic.Mag.plus q5 q44 q175 _
     (@Tropic.Mag.weak q5 q44 q175 q12 q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (@Tropic.Step.promo_cmp q5 q37 q34 _ q174) (@Tropic.Step.cmp_link q5 q12 q17 q37 q203 q206)
     (Tropic.Mag.twoMark q5 q175)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q161 (@Tropic.Step.cmp_link q5 q12 q18 q39 q222 q225)
     (Tropic.Mag.twoMark q5 q175))) :); have q328 := (Tropic.Mag.plus _ _ _ _ q187 _ (Tropic.Mag.plus _ _ _ _ q227 _ q327) :); have q329 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q328
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q329 q333) :) :); have q336 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q335 :); have q342 := (fun
     (q173 : ¬Tropic.Promo q5 true q37 q27) => have q337 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q173 :); have q338 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 25))) q336 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 16))) q337 :); have q339 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q37 _ (@Tropic.Lin.radd q5 q44 q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q27 _ (@Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) rfl)) _ q338 :); (Tropic.Lin.finish q5 q44 true q37 true (Tropic.Pack.spot
     (Nat.pow 65 26)) (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.spot (Nat.pow 65 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 16))))) q339 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q340 :) :);
     have q343 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q342) :); have q352 := (fun (q172 : Tropic.Good q5 true true q24) => have q350 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q349) q172 :);
     (Tropic.Step.cmp_link _ q12 _ _ q343 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Step.prod_left q5 q24 q25 q27 rfl q350) :) :); have q357 := (fun (q171 : ¬Tropic.Cmp q5 q12 q24 q22) =>
     have q353 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) q171 :); have q354 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 13))) q353 2 :);
     (Tropic.Lin.finish q5 q44 true q24 true (Tropic.Pack.spot (Nat.pow 65 14)) (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 14)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 13)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 13))) 2)) (Tropic.Lin.plus _ _ _ _ _ q79 _ q354) 0 q355 q352 :) :); have q360 := (fun
     (q358 : Tropic.Good q5 false false q24) => Tropic.Step.cmp_link _ q12 _ _ q343 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Step.prod_left q5 q24 q25 q27 rfl q358) :); have q362 := (fun (q170 : Tropic.Good q5 false false q21) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q357) q360 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q21 q22 1 rfl) q170) :); have q363 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) _ rfl q362 :); have q364 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q363) _ (@Tropic.Mag.ofUnit q5 q44 q55 _ (@Tropic.Mag.ofMul q5 q44 q24 _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (@Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q37 q27 q343
     (Tropic.Step.cmp_link _ q12 _ _ q203 q206)))) :); have q367 := (fun (q365 : Tropic.Good q5 false false q25) => Tropic.Step.cmp_link _ q12 _ _ q343 (Tropic.Step.cmp_link _ q12 _ _ q203 q206)
     (Tropic.Step.prod_right q5 q24 q25 q27 rfl q365) :); have q393 := (Tropic.Mag.plus _ _ _ _ q392 _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q37 _
     (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q203 q206 (Tropic.Mag.twoMark q5 q55)) _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _
     (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q357) q360 (Tropic.Mag.twoMark q5 q55)) _ (@Tropic.Mag.weak q5 q44 q55 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q39 _
     (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q222 q225 (Tropic.Mag.twoMark q5 q55)))) :); have q432 := (Tropic.Mag.plus _ _ _ _ q431 _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.ofUnit q5 q44 q402 _ q72) _
     (@Tropic.Mag.ofUnit q5 q44 q402 _ q363)) :); have q433 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.ofUnit q5 q44 q402 _ (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.times q5 q44 q402 _
     (@Tropic.Mag.strong q5 q44 q402 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54) 2)) _ q432 :); have q434 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 q402 _ (@Tropic.Mag.ofMul q5 q44 q24 _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q37 q27 q343
     (Tropic.Step.cmp_link _ q12 _ _ q203 q206)))) _ (@Tropic.Mag.ofUnit q5 q44 q402 _ q181) :); have q440 := (Tropic.Mag.plus _ _ _ _ q439 _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q17 _
     (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q203 q206 (Tropic.Mag.twoMark q5 q402)) _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q24 _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q357) q360 (Tropic.Mag.twoMark q5 q402)) _ (@Tropic.Mag.weak q5 q44 q402 q12 q18 _
     (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q222 q225 (Tropic.Mag.twoMark q5 q402)))) :); have q442 := (Tropic.Mag.plus _ _ _ _ q441 _ (@Tropic.Mag.plus q5 q44 q402 _
     (@Tropic.Mag.weak q5 q44 q402 q12 q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q343 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Mag.twoMark q5 q402)) _
     (@Tropic.Mag.weak q5 q44 q402 q12 q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q161 (@Tropic.Step.cmp_link q5 q12 q18 q39 q222 q225) (Tropic.Mag.twoMark q5 q402))) :);
     have q447 := (fun (q399 : Tropic.Cmp q5 q12 q21 q40) => have q435 := (Tropic.Mag.strong _ _ q402 _ _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430
     (Tropic.Step.cmp_link _ _ _ _ q399 q362) :); have q436 := (Tropic.Mag.plus _ _ _ _ q435 _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 _ q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G _) q367 (@Tropic.Mag.leftMark q5 q402 _ q30 q403)) _ (@Tropic.Mag.times q5 q44 q402 _ q404 4)) :); have q437 := (Tropic.Mag.plus _ _ _ _ q433 _
     (Tropic.Mag.plus _ _ _ _ q434 _ q436) :); have q443 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q33 _
     (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q316 q304 (Tropic.Mag.twoMark q5 q402)) _ (@Tropic.Mag.times q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q40 _
     (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q399 q362 (Tropic.Mag.twoMark q5 q402)) 2)) _ q442 :); have q444 := (Tropic.Mag.plus _ _ _ _ q437 _ (Tropic.Mag.plus _ _ _ _ q440 _ q443) :); have q445 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 (Tropic.Step.cmp_link _ _ _ _ q399 q362) _ q444 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q446 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q445 q426) (@Tropic.Mag.forceOut q5 q44 q402 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ (@Tropic.Mag.weak q5 q44 q402 _ _ _ q48 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl)
     (@Scale.R.mod G q2) (@Tropic.Step.cmp_z q5 q15 _ q7 q50) (@Tropic.Mag.leftMark q5 q402 _ q30 q403)) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); (Tropic.Mag.finish _ _ q446 :) :); have q448 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q447 :); have q452 := (fun (q395 : ¬Tropic.Cmp q5 q12 q21 q30) => have q397 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q395 :);
     have q398 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) q397 2 :); have q449 := (Tropic.Lin.plus _ _ _ _ _ q398 (Tropic.Pack.spot (Nat.pow 65 33)) q448 :); have q450 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q21 _ q396) _ q449 :); (Tropic.Lin.finish q5 q44 false q21 true (Tropic.Pack.spot (Nat.pow 65 12)) (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 20)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 65 33)) (Tropic.Pack.spot (Nat.pow 65 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 34)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) 2) (Tropic.Pack.spot
     (Nat.pow 65 33)))) q450 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q362 :) :); have q453 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl)
     (Classical.byContradiction q452) q362 (Tropic.Mag.twoMark q5 q55) :); have q454 := (Tropic.Mag.plus _ _ _ _ q394 _ (Tropic.Mag.times _ _ _ _ q453 2) :); have q456 := (Tropic.Mag.plus _ _ _ _ q455 _ (@Tropic.Mag.plus q5 q44 q55 _
     (@Tropic.Mag.weak q5 q44 q55 q12 q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q343 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Mag.twoMark q5 q55)) _
     (@Tropic.Mag.weak q5 q44 q55 q12 q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q161 (@Tropic.Step.cmp_link q5 q12 q18 q39 q222 q225) (Tropic.Mag.twoMark q5 q55))) :);
     have q457 := (Tropic.Mag.plus _ _ _ _ q393 _ (Tropic.Mag.plus _ _ _ _ q454 _ q456) :); have q481 := (fun (q165 : Tropic.Promo q5 true q6 q9) => have q371 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q165) q125 :);
     have q372 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q371 (Tropic.Mag.rootMark q5 q12) :); have q378 := (fun
     (q369 : Tropic.Cmp q5 q12 q13 q7) => have q370 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (@Tropic.Mag.forceMark q5 q44 q12 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _
     (@Tropic.Mag.plus q5 q44 q12 _ q104 _ (@Tropic.Mag.weak q5 q44 q12 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q369 q117 (Tropic.Mag.rootMark q5 q12)))
     (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q373 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q370 _ q372) _ (@Tropic.Mag.plus q5 q44 q12 _ q124 _ (@Tropic.Mag.weak q5 q44 q12 q12 q6 _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q165) q125 (Tropic.Mag.rootMark q5 q12))) :); have q374 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) _ q373 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q375 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q374 :); have q376 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q12 _ q100) _ q375 :); have q377 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q114 q54 _ q376
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q377 :) :); have q379 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl)
     (Tropic.Step.cost_ub _ _ q378) q117 (Tropic.Mag.twoMark q5 q55) :); have q466 := (fun (q169 : Tropic.Cmp q5 q12 q9 q6) => have q382 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q169 q371 (Tropic.Mag.twoMark q5 q55) :); have q383 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q368 _ q379) _ (Tropic.Mag.plus _ _ _ _ q381 _ q382) :);
     have q384 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q383 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q386 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q367 q384 :); have q389 := (Tropic.Mag.plus _ _ _ _ q364 _ (Tropic.Mag.plus _ _ _ _ q386 _ q388) :); have q390 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _
     (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.ofUnit q5 q44 q55 _ q100) _ (@Tropic.Mag.strong q5 q44 q55 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q73) _ q389 :);
     have q458 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ (Tropic.Mag.plus _ _ _ _ q390 _ q457) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q465 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q458 q460) q464 :); (Tropic.Mag.finish _ _ q465 :) :); have q467 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q466 :); have q471 := (fun
     (q168 : ¬Tropic.Cmp q5 q12 q9 q10) => have q468 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q168 :); have q469 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 3))) q467 (Tropic.Pack.spot (Nat.pow 65 37)) q468 :); (Tropic.Lin.finish q5 q44 false q9 true (Tropic.Pack.spot (Nat.pow 65 2)) (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))
     (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q469) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q371 :) :); have q472 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q471) q371 :); have q474 := (fun
     (q167 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) => have q473 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q167 q472 _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.scaleLB q5 q44 _ q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl))) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q378) q117 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q10 _
     (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) (Classical.byContradiction q471) q371 (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q473 :) :); have q476 := (fun
     (q166 : Tropic.Cmp q5 (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) q166) (Classical.byContradiction q474) :);
     have q477 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q378) q117 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ _ q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Scale.res G q6)) q371 (Tropic.Mag.rootMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q478 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q477 :); have q479 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q478) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q371 (Tropic.Mag.twoMark q5 (Scale.v G))) _
     (@Tropic.Mag.strong q5 q44 _ q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q466 q125)) :); have q480 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q476 q54 _ q479 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q480 :) :); have q482 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q481 :); have q498 := (fun (q164 : ¬Tropic.Promo q5 true q6 q10) => have q483 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q164 :);
     have q484 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) q482 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 37))) q483 :); have q485 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q44 _ q6 _ q45) _ q484 :); (Tropic.Lin.finish q5 q44 true q6 true (Tropic.Pack.spot (Nat.pow 65 3)) (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 37))))) q485 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q496 :) :); have q499 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q498) :); have q502 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 q44 q175 _ q363) _ (@Tropic.Mag.ofUnit q5 q44 q175 _ (@Tropic.Mag.ofMul q5 q44 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q37 q27 q343 (Tropic.Step.cmp_link _ q12 _ _ q203 q206)))) :); have q507 := (Tropic.Mag.plus _ _ _ _ q506 _ (@Tropic.Mag.plus q5 q44 q175 _ q207 _
     (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q357) q360
     (Tropic.Mag.twoMark q5 q175)) _ q226)) :); have q508 := (Tropic.Mag.plus _ _ _ _ q325 _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q343 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Mag.twoMark q5 q175)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q161 (@Tropic.Step.cmp_link q5 q12 q18 q39 q222 q225) (Tropic.Mag.twoMark q5 q175))) :); have q509 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q175 _ q317 _
     (@Tropic.Mag.times q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q452) q362
     (Tropic.Mag.twoMark q5 q175)) 2)) _ q508 :); have q513 := (fun (q501 : Tropic.Cmp q5 q12 q13 q7) => have q503 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q367 (@Tropic.Mag.forceMark q5 q44 q175 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.ofUnit q5 q44 q175 _
     (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q501 q117 (Tropic.Mag.twoMark q5 q175)))
     (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q504 := (Tropic.Mag.plus _ _ _ _ q503 _ (@Tropic.Mag.plus q5 q44 q175 _ (Tropic.Mag.ofUnit _ _ q175 _ q181) _ (@Tropic.Mag.times q5 q44 q175 _ q185 6)) :);
     have q505 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.plus q5 q44 q175 _ (Tropic.Mag.ofUnit _ _ q175 _ q100) _ (@Tropic.Mag.strong q5 q44 q175 q15 q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ (@Tropic.Mag.plus q5 q44 q175 _ q176 _ (@Tropic.Mag.ofUnit q5 q44 q175 _ q72))) _ (Tropic.Mag.plus _ _ _ _ q502 _ q504) :); have q510 := (Tropic.Mag.plus _ _ _ _ q505 _
     (Tropic.Mag.plus _ _ _ _ q507 _ q509) :); have q511 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q510 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q511 q333) :) :); have q514 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q513) q117
     (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q524 := (fun (q516 : Tropic.Cmp q5 q12 q9 q6) => have q517 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ q368 _ (@Tropic.Mag.weak q5 q44 q55 q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q513) q117 (Tropic.Mag.twoMark q5 q55))) _ (@Tropic.Mag.plus q5 q44 q55 _ q381 _ (@Tropic.Mag.weak q5 q44 q55 q12 q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q516 (@Tropic.Step.cmp_link q5 q12 q13 q9 (Tropic.Step.cost_ub _ _ q513) q117) (Tropic.Mag.twoMark q5 q55))) :);
     have q518 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q517 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q519 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q367 q518 :); have q520 := (Tropic.Mag.plus _ _ _ _ q364 _ (Tropic.Mag.plus _ _ _ _ q519 _ q388) :); have q521 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _
     (@Tropic.Mag.plus q5 q44 q55 _ (Tropic.Mag.ofUnit _ _ q55 _ q100) _ (@Tropic.Mag.strong q5 q44 q55 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q73) _ q520 :); have q522 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ (Tropic.Mag.plus _ _ _ _ q521 _ q457) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q523 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q522 q460) q464 :);
     (Tropic.Mag.finish _ _ q523 :) :); have q525 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q524 :); have q528 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_ub _ _ q513) q117 :);
     have q530 := (fun (q515 : ¬Tropic.Cmp q5 q12 q9 q10) => have q526 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q515 :); have q527 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 3))) q525 (Tropic.Pack.spot (Nat.pow 65 37)) q526 :); (Tropic.Lin.finish q5 q44 false q9 true (Tropic.Pack.spot (Nat.pow 65 2)) (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 3))) (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q527) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q528 :) :); have q531 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) (Classical.byContradiction q530) q528 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q532 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q500) _
     (Tropic.Mag.plus _ _ _ _ q514 _ q531) :); have q534 := (fun (q163 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) => have q533 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q163 (Tropic.Step.cmp_link _ q12 _ _ q499 q125) _ q532 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q533 :) :); have q536 := (fun (q162 : Tropic.Cmp q5
     (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) q162) (Classical.byContradiction q534) :); have q537 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.plus q5 q44 _ _ q514 _ (@Tropic.Mag.weak q5 q44 _ _ q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Scale.res G q6)) q528 (Tropic.Mag.rootMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q538 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q537 :); have q539 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q538) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q528 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.strong q5 q44 _ q12 q6 _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q524 q125)) :); have q540 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q536 q54 _ q539 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q540 :) :); have q542 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q541 :); have q548 := (fun (q160 : ¬Tropic.Cmp q5 q12 q39 q29) => have q543 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) q160 :);
     have q544 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) q542 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 18))) q543 :); have q545 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q39 _
     (@Tropic.Lin.radd q5 q44 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) rfl)) _ q544 :); (Tropic.Lin.finish q5 q44 true q39 true
     (Tropic.Pack.spot (Nat.pow 65 31)) (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.spot (Nat.pow 65 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 18))))) q545 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q546 :) :);
     have q551 := (fun (q159 : Tropic.Good q5 true true q24) => have q549 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q349) q159 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q548)
     (Tropic.Step.cmp_link _ q12 _ _ q222 q225) (Tropic.Step.prod_left q5 q24 q28 q29 rfl q549) :) :); have q555 := (fun (q158 : ¬Tropic.Cmp q5 q12 q24 q22) => have q552 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) q158 :); have q553 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 13))) q552 2 :); (Tropic.Lin.finish q5 q44 true q24 true (Tropic.Pack.spot (Nat.pow 65 14))
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 13)) 2))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 13))) 2)) (Tropic.Lin.plus _ _ _ _ _ q79 _ q553) 0 q355 q551 :) :); have q558 := (fun (q556 : Tropic.Good q5 false false q24) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q548) (Tropic.Step.cmp_link _ q12 _ _ q222 q225) (Tropic.Step.prod_left q5 q24 q28 q29 rfl q556) :); have q560 := (fun (q157 : Tropic.Good q5 false false q21) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q555) q558 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q21 q22 1 rfl) q157) :); have q561 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) _ rfl q560 :); have q562 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q561) _ (@Tropic.Mag.ofUnit q5 q44 q55 _ (@Tropic.Mag.ofMul q5 q44 q24 _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q28 _ (@Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q39 q29 (Classical.byContradiction q548)
     (Tropic.Step.cmp_link _ q12 _ _ q222 q225)))) :); have q565 := (fun (q563 : Tropic.Good q5 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q548) (Tropic.Step.cmp_link _ q12 _ _ q222 q225)
     (Tropic.Step.prod_right q5 q24 q28 q29 rfl q563) :); have q572 := (Tropic.Mag.plus _ _ _ _ q571 _ (@Tropic.Mag.plus q5 q44 q55 _ q391 _ (@Tropic.Mag.weak q5 q44 q55 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) q206 (Tropic.Mag.twoMark q5 q55))) :); have q589 := (fun (q573 : ¬Tropic.Cmp q5 q12 q21 q30) => have q575 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q573 :); have q576 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) q575 2 :); have q581 := (fun (q574 : ¬Tropic.Cmp q5 q12 q21 q40) =>
     have q577 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q574 :); have q578 := (Tropic.Lin.plus _ _ _ _ _ q576 (Tropic.Pack.spot (Nat.pow 65 33)) q577 :);
     have q579 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q396) _ q578 :); (Tropic.Lin.finish q5 q44 false q21 true (Tropic.Pack.spot (Nat.pow 65 12)) (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 20)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 33)) (Tropic.Pack.spot (Nat.pow 65 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 34)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 20))) 2) (Tropic.Pack.spot (Nat.pow 65 33)))) q579 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q560 :) :); have q582 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q581) q560 :);
     have q585 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q316 q304 (Tropic.Mag.twoMark q5
     (Scale.v G))) _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q573 (Tropic.Step.cmp_z _ _ _ _ q180)) 4)) _
     (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q40 _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) (Classical.byContradiction q581) q560
     (Tropic.Mag.twoMark q5 (Scale.v G))) 4) _ (@Tropic.Mag.weak q5 q44 _ q12 q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q32 _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q290)
     (Tropic.Step.cmp_link _ q12 _ _ q291 q294) (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q586 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ _ q40 _
     (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 q582) 3) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) q19 _
     (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) q206 (Tropic.Mag.twoMark q5 (Scale.v G))))) _ q585 :); have q587 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q583 _ q584) _ q586 :);
     have q588 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 q582 _ q587 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q588 :) :);
     have q590 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q589) q560 (Tropic.Mag.twoMark q5 q55) :);
     have q592 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q590 2) _ q591 :); have q628 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 q234 _ q561) _ (@Tropic.Mag.ofUnit q5 q44 q234 _ (@Tropic.Mag.ofMul q5 q44 q24 _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q28 _ (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q39 q29 (Classical.byContradiction q548)
     (Tropic.Step.cmp_link _ q12 _ _ q222 q225)))) :); have q636 := (Tropic.Mag.plus _ _ _ _ q635 _ (@Tropic.Mag.plus q5 q44 q234 _ (@Tropic.Mag.weak q5 q44 q234 q12 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) q19 _
     (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70 (@Tropic.Mag.twoMark q5 q234)) _ (@Tropic.Mag.weak q5 q44 q234 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) q206 (@Tropic.Mag.twoMark q5 q234))) :); have q637 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q316 q304 (Tropic.Mag.twoMark q5 q234) :); have q638 := (Tropic.Mag.plus _ _ _ _ q637 _ (@Tropic.Mag.plus q5 q44 q234 _ (@Tropic.Mag.times q5 q44 q234 _
     (@Tropic.Mag.weak q5 q44 q234 q12 q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q589) q560 (Tropic.Mag.twoMark q5 q234)) 2) _
     (@Tropic.Mag.weak q5 q44 q234 q12 q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q32 _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q290) (Tropic.Step.cmp_link _ q12 _ _ q291 q294)
     (Tropic.Mag.twoMark q5 q234))) :); have q672 := (fun (q86 : Tropic.Cmp q5 q12 q18 q29) => have q593 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q18 _
     (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) q86 q225 (Tropic.Mag.twoMark q5 q55)) _ (@Tropic.Mag.weak q5 q44 q55 q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _
     (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q555) q558 (Tropic.Mag.twoMark q5 q55))) _ (Tropic.Mag.plus _ _ _ _ q394 _ q592) :); have q613 := (fun (q98 : Tropic.Promo q5 true q43 q9) =>
     have q141 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q98) q140 :); have q142 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl)
     (Tropic.Step.cost_lb q5 q9) q141 (Tropic.Mag.rootMark q5 q12) :); have q148 := (fun (q102 : Tropic.Cmp q5 q12 q13 q7) => have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q102 q117 (Tropic.Mag.rootMark q5 q12) :); have q119 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q104 _ q118)
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q120 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q119 :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q120 _ q142) _
     (@Tropic.Mag.plus q5 q44 q12 _ q124 _ (@Tropic.Mag.plus q5 q44 q12 _ (@Tropic.Mag.weak q5 q44 q12 q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q43 _ (Tropic.spot_intro q5 q44 39 q43 65 rfl rfl)
     (Classical.byContradiction q139) q125 (Tropic.Mag.rootMark q5 q12)) _ (@Tropic.Mag.weak q5 q44 q12 q12 q43 _ (Tropic.spot_intro q5 q44 39 q43 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q98) q140 (Tropic.Mag.rootMark q5 q12)))) :); have q144 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) _ q143 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q145 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q100) _ q145 :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q114 q54 _ q146 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Mag.weak _ _ _ q12 _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q148) q117 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Scale.res G q6)) q141 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q151 := (Tropic.Mag.plus _ _ _ _ q101 _
     (Tropic.Mag.plus _ _ _ _ q149 _ q150) :); have q152 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q151 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q153 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q152 :); have q155 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q141
     (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q597 := (fun (q156 : Tropic.Cmp q5 q12 q9 q6) => have q566 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 q55 _
     (@Tropic.Mag.plus q5 q44 q55 _ q368 _ (@Tropic.Mag.weak q5 q44 q55 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q148) q117
     (Tropic.Mag.twoMark q5 q55))) _ (@Tropic.Mag.plus q5 q44 q55 _ q381 _ (@Tropic.Mag.weak q5 q44 q55 q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q156 q141
     (Tropic.Mag.twoMark q5 q55)))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q568 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q567 q565 q566 :);
     have q569 := (Tropic.Mag.plus _ _ _ _ q568 _ (@Tropic.Mag.ofUnit q5 q44 q55 _ q181) :); have q570 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.ofUnit q5 q44 q55 _ q100) _
     (@Tropic.Mag.strong q5 q44 q55 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q73) _ (Tropic.Mag.plus _ _ _ _ q562 _ q569) :); have q594 := (Tropic.Mag.plus _ _ _ _ q570 _
     (Tropic.Mag.plus _ _ _ _ q572 _ q593) :); have q595 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q594 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q596 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q595 q460) q464 :); (Tropic.Mag.finish _ _ q596 :) :); have q598 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q597 q125 :); have q599 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q153) _ (Tropic.Mag.plus _ _ _ _ q155 _ q598) :); have q601 := (fun (q99 : ¬Tropic.Cmp q5
     (Scale.v G) q6 q7) => have q600 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q99 q54 _ q599 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     (Tropic.Mag.finish _ _ q600 :) :); have q602 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q6) (Classical.byContradiction q601) :); have q603 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) q602 :);
     have q605 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q597 :); have q610 := (fun (q604 : ¬Tropic.Cmp q5 q12 q9 q10) => have q606 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q604 :); have q607 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) q605 (Tropic.Pack.spot (Nat.pow 65 37)) q606 :); (Tropic.Lin.finish q5 q44 false q9 true
     (Tropic.Pack.spot (Nat.pow 65 2)) (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q607) 0 q608 q141 :) :);
     have q611 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q610) q141 :); have q612 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q603 q611 _
     (@Tropic.Mag.plus q5 q44 _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q500) _ (@Tropic.Mag.plus q5 q44 _ _ q149 _ (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q10 _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl)
     (Classical.byContradiction q610) q141 (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q612 :) :); have q614 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q613 :); have q618 := (fun (q89 : ¬Tropic.Promo q5 true q43 q10) => have q615 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q89 :);
     have q616 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) q614 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 37))) q615 :); (Tropic.Lin.finish q5 q44 true q43 false (Tropic.Pack.spot (Nat.pow 65 39))
     (Tropic.spot_intro q5 q44 39 q43 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 65 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 65 39)) (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 38)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 37))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q616) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q493 :) :); have q619 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q618) :); have q639 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q234 _ (@Tropic.Mag.weak q5 q44 q234 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q29 _
     (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) q86 q225 (@Tropic.Mag.twoMark q5 q234)) _ (@Tropic.Mag.weak q5 q44 q234 q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl)
     (Classical.byContradiction q555) q558 (@Tropic.Mag.twoMark q5 q234))) _ q638 :); have q643 := (fun (q620 : Tropic.Cmp q5 q12 q13 q7) => have q629 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _
     (@Tropic.Mag.plus q5 q44 q234 _ (@Tropic.Mag.ofUnit q5 q44 q234 _ (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.weak q5 q44 q234 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q620 q117 (@Tropic.Mag.twoMark q5 q234))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q630 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q567 q565 q629 :); have q631 := (Tropic.Mag.plus _ _ _ _ q630 _ (@Tropic.Mag.ofUnit q5 q44 q234 _ q181) :); have q632 := (Tropic.Mag.plus _ _ _ _ q627 _
     (Tropic.Mag.plus _ _ _ _ q628 _ q631) :); have q640 := (Tropic.Mag.plus _ _ _ _ q632 _ (Tropic.Mag.plus _ _ _ _ q636 _ q639) :); have q641 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q640 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q624 q641) :) :); have q644 := (Tropic.Mag.weak _ _ _ q12 _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q643) q117 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q655 := (fun (q646 : Tropic.Cmp q5 q12 q9 q6) =>
     have q647 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ q368 _ (@Tropic.Mag.weak q5 q44 q55 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl)
     (Tropic.Step.cost_ub _ _ q643) q117 (Tropic.Mag.twoMark q5 q55))) _ (@Tropic.Mag.plus q5 q44 q55 _ q381 _ (@Tropic.Mag.weak q5 q44 q55 q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q6 _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q646 (@Tropic.Step.cmp_link q5 q12 q13 q9 (Tropic.Step.cost_ub _ _ q643) q117) (Tropic.Mag.twoMark q5 q55))) :); have q648 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q647 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q649 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q567 q565 q648 :); have q650 := (Tropic.Mag.plus _ _ _ _ q649 _ (@Tropic.Mag.ofUnit q5 q44 q55 _ q181) :); have q651 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _
     (@Tropic.Mag.plus q5 q44 q55 _ (Tropic.Mag.ofUnit _ _ q55 _ q100) _ (@Tropic.Mag.strong q5 q44 q55 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q73) _ (Tropic.Mag.plus _ _ _ _ q562 _ q650) :);
     have q652 := (Tropic.Mag.plus _ _ _ _ q651 _ (Tropic.Mag.plus _ _ _ _ q572 _ q593) :); have q653 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q652
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q654 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q653 q460) q464 :); (Tropic.Mag.finish _ _ q654 :) :); have q656 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q655 :); have q659 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_ub _ _ q643) q117 :); have q661 := (fun (q645 : ¬Tropic.Cmp q5 q12 q9 q10) =>
     have q657 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q645 :); have q658 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) q656 (Tropic.Pack.spot
     (Nat.pow 65 37)) q657 :); (Tropic.Lin.finish q5 q44 false q9 true (Tropic.Pack.spot (Nat.pow 65 2)) (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.spot (Nat.pow 65 37))))
     (Tropic.Lin.plus _ _ _ _ _ q46 _ q658) 0 q608 q659 :) :); have q662 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) (Classical.byContradiction q661) q659
     (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q663 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q500) _ (Tropic.Mag.plus _ _ _ _ q644 _ q662) :); have q665 := (fun (q88 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) =>
     have q664 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q88 (Tropic.Step.cmp_link _ q12 _ _ q619 q140) _ q663 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     (Tropic.Mag.finish _ _ q664 :) :); have q667 := (fun (q87 : Tropic.Cmp q5 (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) q87)
     (Classical.byContradiction q665) :); have q668 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.plus q5 q44 _ _ q644 _ (@Tropic.Mag.weak q5 q44 _ _ q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Scale.res G q6)) q659 (Tropic.Mag.rootMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q669 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q668 :); have q670 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q669) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q659 (Tropic.Mag.twoMark q5 (Scale.v G))) _
     (@Tropic.Mag.strong q5 q44 _ q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q655 q125)) :); have q671 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q667 q54 _ q670 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q671 :) :); have q673 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q548) (Tropic.Step.cmp_link _ q12 _ _ q222 q225) :); have q674 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q672 q673 _
     (@Tropic.Mag.plus q5 q44 q12 _ (@Tropic.Mag.weak q5 q44 q12 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q222 q225 (Tropic.Mag.rootMark q5 q12)) _
     (@Tropic.Mag.weak q5 q44 q12 q12 q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) (Classical.byContradiction q548) (Tropic.Step.cmp_link _ q12 _ _ q222 q225)
     (Tropic.Mag.rootMark q5 q12))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q674 :) :); have q676 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q675 :);
     have q677 := (Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) q676 :); have q681 := (fun (q83 : ¬Tropic.Promo q5 true q17 q27) => have q678 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q83 :); have q679 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 16))) q678 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 27)))
     (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q191 q192) :); (Tropic.Lin.finish q5 q44 true q17 true (Tropic.Pack.spot (Nat.pow 65 9)) (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.spot (Nat.pow 65 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 27))
     (Tropic.Pack.spot (Nat.pow 65 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 9))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 27))))) (Tropic.Lin.plus _ _ _ _ _ q677 _ q679) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q200 :) :); have q682 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q681) :); have q685 := (fun
     (q82 : Tropic.Good q5 true true q24) => have q683 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q349) q82 :); (Tropic.Step.cmp_link _ q12 _ _ q682 q206 (Tropic.Step.prod_left q5 q24 q25 q27 rfl q683) :) :); have q687 := (fun
     (q76 : ¬Tropic.Cmp q5 q12 q24 q22) => have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) q76 :); have q81 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 13))) q80 2 :); (Tropic.Lin.finish q5 q44 true q24 true (Tropic.Pack.spot (Nat.pow 65 14)) (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 65 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 13)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 13))) 2)) (Tropic.Lin.plus _ _ _ _ _ q79 _ q81) 0
     (@Tropic.checked q5 q44 _ 65 rfl rfl) q685 :) :); have q690 := (fun (q688 : Tropic.Good q5 false false q24) => Tropic.Step.cmp_link _ q12 _ _ q682 q206 (Tropic.Step.prod_left q5 q24 q25 q27 rfl q688) :); have q692 := (fun
     (q75 : Tropic.Good q5 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q687) q690 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q21 q22 1 rfl) q75) :); have q693 := (Tropic.Mag.ofPow _ _ _ _
     (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) _ rfl q692 :); have q694 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q693) 2 :); have q695 := (Tropic.Mag.plus _ _ _ _ q694 _
     (@Tropic.Mag.ofUnit q5 q44 q55 _ (@Tropic.Mag.ofMul q5 q44 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl
     (@Tropic.Step.cmp_link q5 q12 q17 q27 q682 q206))) :); have q709 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q693) _ (@Tropic.Mag.ofUnit q5 q44 q55 _ (@Tropic.Mag.ofMul q5 q44 q24 _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q17 q27 q682 q206))) :); have q712 := (fun
     (q710 : Tropic.Good q5 false false q25) => Tropic.Step.cmp_link _ q12 _ _ q682 q206 (Tropic.Step.prod_right q5 q24 q25 q27 rfl q710) :); have q729 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q687) q690 (Tropic.Mag.twoMark q5 q55) :); have q757 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 _ _ q72) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ _ q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G _) q206 (Tropic.Mag.rootMark q5 (Scale.v G))) _ (@Tropic.Mag.ofUnit q5 q44 _ _ q181)) :);
     have q786 := (Tropic.Mag.plus _ _ _ _ q177 _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.ofUnit q5 q44 q175 _ q72) _ (@Tropic.Mag.times q5 q44 q175 _ (@Tropic.Mag.ofUnit q5 q44 q175 _ q693) 2)) :);
     have q961 := (Tropic.Mag.plus _ _ _ _ q960 _ (@Tropic.Mag.plus q5 q44 q175 _ q188 _ (@Tropic.Mag.weak q5 q44 q175 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q682 q206
     (Tropic.Mag.twoMark q5 q175))) :); have q1013 := (fun (q698 : Tropic.Promo q5 true q18 q34) => have q733 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q698) q225 :); have q737 := (fun
     (q732 : Tropic.Promo q5 false q34 q38) => have q734 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q732) q733 :); have q735 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ _ q17 _
     (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G _) q206 (Tropic.Mag.rootMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q16 _
     (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) q19 _ (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 (Scale.v G)))) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q38 _ (Tropic.spot_intro q5 q44 28 q38 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q732) q733 (Tropic.Mag.twoMark q5 (Scale.v G))) _
     (@Tropic.Mag.weak q5 q44 _ q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q698) q225 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
     have q736 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 28 q38 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q303 q734 _ (Tropic.Mag.plus _ _ _ _ q308 _ q735) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     (Tropic.Mag.finish _ _ q736 :) :); have q738 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 28 q38 65 rfl rfl) q737 :); have q741 := (fun (q730 : ¬Tropic.Promo q5 true q34 q33) =>
     have q731 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q730 :); have q739 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29))) q731 (Tropic.Pack.spot
     (Nat.pow 65 28)) q738 :); (Tropic.Lin.finish q5 q44 true q34 true (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 65 28)) (Tropic.Pack.spot (Nat.pow 65 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29))) (Tropic.Pack.spot (Nat.pow 65 28))))
     (Tropic.Lin.plus _ _ _ _ _ q229 _ q739) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q698) :) :); have q742 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q741) :);
     have q743 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q742 q733 (Tropic.Mag.twoMark q5 q55) :); have q777 := (fun
     (q702 : Tropic.Promo q5 true q6 q9) => have q715 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q702) q125 :); have q716 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q715 (Tropic.Mag.rootMark q5 q12) :); have q722 := (fun (q713 : Tropic.Cmp q5 q12 q13 q7) => have q714 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (@Tropic.Mag.forceMark q5 q44 q12 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 q12 _ q104 _ (@Tropic.Mag.weak q5 q44 q12 q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q713 q117 (Tropic.Mag.rootMark q5 q12))) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q717 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q714 _ q716) _ (@Tropic.Mag.plus q5 q44 q12 _ q124 _ (@Tropic.Mag.weak q5 q44 q12 q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q702) q125 (Tropic.Mag.rootMark q5 q12))) :); have q718 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) _ q717 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q719 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q718 :); have q720 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q100) _ q719 :); have q721 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q114 q54 _ q720 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q721 :) :); have q723 := (Tropic.Mag.weak _ _ _ q12 _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q722) q117 (Tropic.Mag.twoMark q5 q55) :); have q762 := (fun (q706 : Tropic.Cmp q5 q12 q9 q6) =>
     have q724 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q368 _ q723) _ (@Tropic.Mag.plus q5 q44 q55 _ q381 _ (@Tropic.Mag.weak q5 q44 q55 q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q6 _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q706 q715 (Tropic.Mag.twoMark q5 q55))) :); have q725 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q724 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q726 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q712 q725 :); have q727 := (Tropic.Mag.plus _ _ _ _ q726 _
     (@Tropic.Mag.ofUnit q5 q44 q55 _ q181) :); have q728 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.plus q5 q44 q55 _ (Tropic.Mag.ofUnit _ _ q55 _ q100) _ (@Tropic.Mag.strong q5 q44 q55 q15 q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q73) _ (Tropic.Mag.plus _ _ _ _ q709 _ q727) :); have q748 := (fun (q708 : Tropic.Cmp q5 q12 q21 q30) => have q744 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q729 _ q743) _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.times q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q30 _
     (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q708 q692 (Tropic.Mag.twoMark q5 q55)) 2) _ (@Tropic.Mag.plus q5 q44 q55 _ q591 _ (@Tropic.Mag.weak q5 q44 q55 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q698) q225 (Tropic.Mag.twoMark q5 q55)))) :); have q745 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ q571 _ (@Tropic.Mag.plus q5 q44 q55 _ q391 _
     (@Tropic.Mag.weak q5 q44 q55 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q682 q206 (Tropic.Mag.twoMark q5 q55)))) _ q744 :); have q746 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ (Tropic.Mag.plus _ _ _ _ q728 _ q745) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q747 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q746 q460) q464 :);
     (Tropic.Mag.finish _ _ q747 :) :); have q749 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q748 :); have q750 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 20))) q749 2 :); have q755 := (fun (q707 : ¬Tropic.Cmp q5 q12 q21 q40) => have q751 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q707 :);
     have q752 := (Tropic.Lin.plus _ _ _ _ _ q750 (Tropic.Pack.spot (Nat.pow 65 33)) q751 :); have q753 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q396) _ q752 :); (Tropic.Lin.finish q5 q44 false q21 true
     (Tropic.Pack.spot (Nat.pow 65 12)) (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 34)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 20)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 33)) (Tropic.Pack.spot (Nat.pow 65 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 34)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) 2) (Tropic.Pack.spot (Nat.pow 65 33)))) q753 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q692 :) :);
     have q756 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q755) q692 :); have q758 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ q12 q30 _
     (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q748 (Tropic.Step.cmp_z _ _ _ _ q180)) 4) _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q21 _
     (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q40 _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) (Classical.byContradiction q755) q692 (Tropic.Mag.twoMark q5 (Scale.v G))) 4)) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q32 _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q290) (Tropic.Step.cmp_link _ q12 _ _ q291 q294) (Tropic.Mag.twoMark q5
     (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q698) q225 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
     have q759 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ _ q40 _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 q756) 3) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) q19 _ (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl)
     (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q742 q733
     (Tropic.Mag.twoMark q5 (Scale.v G))))) _ q758 :); have q760 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q583 _ q757) _ q759 :); have q761 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 q756 _ q760 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q761 :) :); have q763 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q762 :); have q767 := (fun (q705 : ¬Tropic.Cmp q5 q12 q9 q10) => have q764 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q705 :);
     have q765 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) q763 (Tropic.Pack.spot (Nat.pow 65 37)) q764 :); (Tropic.Lin.finish q5 q44 false q9 true (Tropic.Pack.spot (Nat.pow 65 2))
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q765) 0 q608 q715 :) :); have q768 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q767) q715 :); have q770 := (fun (q704 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) => have q769 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q704 q768 _ (@Tropic.Mag.plus q5 q44 _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q500) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q722) q117 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q10 _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) (Classical.byContradiction q767) q715 (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     (Tropic.Mag.finish _ _ q769 :) :); have q772 := (fun (q703 : Tropic.Cmp q5 (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) q703)
     (Classical.byContradiction q770) :); have q773 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q722) q117 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ _ q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Scale.res G q6)) q715 (Tropic.Mag.rootMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q774 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q773 :); have q775 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q774) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q715 (Tropic.Mag.twoMark q5 (Scale.v G))) _
     (@Tropic.Mag.strong q5 q44 _ q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q762 q125)) :); have q776 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q772 q54 _ q775 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q776 :) :); have q778 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q777 :); have q783 := (fun (q701 : ¬Tropic.Promo q5 true q6 q10) => have q779 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q701 :);
     have q780 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) q778 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 37))) q779 :); have q781 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q44 _ q6 _ q45) _ q780 :); (Tropic.Lin.finish q5 q44 true q6 true (Tropic.Pack.spot (Nat.pow 65 3)) (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 37))))) q781 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q496 :) :); have q784 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q783) :); have q803 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q741) :); have q807 := (fun (q802 : ¬Tropic.Cmp q5 q12 q33 q32) => have q804 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) q802 :);
     have q805 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 30))) q804 2 :); (Tropic.Lin.finish q5 q44 true q33 true (Tropic.Pack.spot (Nat.pow 65 29)) (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 30)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 30))) 2)) (Tropic.Lin.plus _ _ _ _ _ q277 _ q805) 0 q322 q803 :) :); have q808 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl)
     (Classical.byContradiction q807) (Tropic.Step.cmp_link _ q12 _ _ q742 q733) (Tropic.Mag.twoMark q5 q175) :); have q809 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q742 q733 (Tropic.Mag.twoMark q5 q175)) 2) _ (Tropic.Mag.times _ _ _ _ q808 2) :); have q944 := (fun (q788 : Tropic.Cmp q5 q12 q39 q34) =>
     have q814 := (fun (q801 : Tropic.Promo q5 true q37 q34) => have q810 := (Tropic.Mag.plus _ _ _ _ q809 _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (@Tropic.Step.promo_cmp q5 q37 q34 _ q801) (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Mag.twoMark q5 q175)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q39 _
     (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q788 (Tropic.Step.cmp_link _ q12 _ _ q222 q225) (Tropic.Mag.twoMark q5 q175))) :); have q811 := (Tropic.Mag.plus _ _ _ _ q187 _
     (Tropic.Mag.plus _ _ _ _ q227 _ q810) :); have q812 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q811 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q812 q333) :) :); have q815 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q814 :); have q820 := (fun (q800 : ¬Tropic.Promo q5 true q37 q27) =>
     have q816 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q800 :); have q817 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) q815 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 16))) q816 :); have q818 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q37 _ (@Tropic.Lin.radd q5 q44 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q37 _
     (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) rfl)) _ q817 :); (Tropic.Lin.finish q5 q44 true q37 true (Tropic.Pack.spot (Nat.pow 65 26)) (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.spot (Nat.pow 65 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 16))))) q818 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q340 :) :); have q821 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q820) :); have q824 := (fun (q799 : Tropic.Good q5 true true q24) =>
     have q822 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q349) q799 :); (Tropic.Step.cmp_link _ q12 _ _ q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Step.prod_left q5 q24 q25 q27 rfl q822) :) :); have q828 := (fun
     (q798 : ¬Tropic.Cmp q5 q12 q24 q22) => have q825 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) q798 :); have q826 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 13))) q825 2 :); (Tropic.Lin.finish q5 q44 true q24 true (Tropic.Pack.spot (Nat.pow 65 14)) (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 65 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 13)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 13))) 2))
     (Tropic.Lin.plus _ _ _ _ _ q79 _ q826) 0 q355 q824 :) :); have q831 := (fun (q829 : Tropic.Good q5 false false q24) => Tropic.Step.cmp_link _ q12 _ _ q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206)
     (Tropic.Step.prod_left q5 q24 q25 q27 rfl q829) :); have q833 := (fun (q797 : Tropic.Good q5 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q828) q831 (@Iff.mpr _ _
     (@Tropic.Step.pow_zero_link q5 q21 q22 1 rfl) q797) :); have q834 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) _ rfl q833 :);
     have q835 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q834) _ (@Tropic.Mag.ofUnit q5 q44 q55 _ (@Tropic.Mag.ofMul q5 q44 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _
     (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q37 q27 q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206)))) :); have q838 := (fun
     (q836 : Tropic.Good q5 false false q25) => Tropic.Step.cmp_link _ q12 _ _ q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Step.prod_right q5 q24 q25 q27 rfl q836) :); have q855 := (Tropic.Mag.plus _ _ _ _ q392 _
     (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q203 q206 (Tropic.Mag.twoMark q5 q55)) _
     (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q828) q831 (Tropic.Mag.twoMark q5 q55)) _
     (@Tropic.Mag.weak q5 q44 q55 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q222 q225 (Tropic.Mag.twoMark q5 q55)))) :); have q860 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.ofUnit q5 q44 q402 _ (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.times q5 q44 q402 _ (@Tropic.Mag.strong q5 q44 q402 q15 q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54) 2)) _ (@Tropic.Mag.plus q5 q44 q402 _ q431 _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.ofUnit q5 q44 q402 _ q72) _ (@Tropic.Mag.ofUnit q5 q44 q402 _ q834))) :);
     have q861 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 q402 _ (@Tropic.Mag.ofMul q5 q44 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q37 q27 q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206)))) _ (@Tropic.Mag.ofUnit q5 q44 q402 _ q181) :); have q865 := (Tropic.Mag.plus _ _ _ _ q439 _
     (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q203 q206 (Tropic.Mag.twoMark q5 q402)) _
     (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q828) q831
     (Tropic.Mag.twoMark q5 q402)) _ (@Tropic.Mag.weak q5 q44 q402 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q222 q225 (Tropic.Mag.twoMark q5 q402)))) :); have q870 := (fun
     (q859 : Tropic.Cmp q5 q12 q21 q40) => have q862 := (Tropic.Mag.strong _ _ q402 _ _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 (Tropic.Step.cmp_link _ _ _ _ q859 q833) :);
     have q863 := (Tropic.Mag.plus _ _ _ _ q862 _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 _ q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G _) q838
     (@Tropic.Mag.leftMark q5 q402 _ q30 q403)) _ (@Tropic.Mag.times q5 q44 q402 _ q404 4)) :); have q864 := (Tropic.Mag.plus _ _ _ _ q860 _ (Tropic.Mag.plus _ _ _ _ q861 _ q863) :); have q866 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q742 q733 (Tropic.Mag.twoMark q5 q402)) _
     (@Tropic.Mag.times q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q40 _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q859 q833 (Tropic.Mag.twoMark q5 q402)) 2)) _
     (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q32 _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q807)
     (Tropic.Step.cmp_link _ q12 _ _ q742 q733) (Tropic.Mag.twoMark q5 q402)) _ (@Tropic.Mag.plus q5 q44 q402 _ (@Tropic.Mag.weak q5 q44 q402 q12 q37 _ (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Mag.twoMark q5 q402)) _ (@Tropic.Mag.weak q5 q44 q402 q12 q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q788 (Tropic.Step.cmp_link _ q12 _ _ q222 q225) (Tropic.Mag.twoMark q5 q402)))) :); have q867 := (Tropic.Mag.plus _ _ _ _ q864 _ (Tropic.Mag.plus _ _ _ _ q865 _ q866) :);
     have q868 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 (Tropic.Step.cmp_link _ _ _ _ q859 q833) _ q867 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q869 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q868 q426) (@Tropic.Mag.forceOut q5 q44 q402 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ (@Tropic.Mag.weak q5 q44 q402 _ _ _ q48 q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G q2) (@Tropic.Step.cmp_z q5 q15 _ q7 q50) (@Tropic.Mag.leftMark q5 q402 _ q30 q403)) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); (Tropic.Mag.finish _ _ q869 :) :);
     have q871 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q870 :); have q875 := (fun (q856 : ¬Tropic.Cmp q5 q12 q21 q30) => have q857 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q856 :); have q858 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) q857 2 :); have q872 := (Tropic.Lin.plus _ _ _ _ _ q858 (Tropic.Pack.spot
     (Nat.pow 65 33)) q871 :); have q873 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q396) _ q872 :); (Tropic.Lin.finish q5 q44 false q21 true (Tropic.Pack.spot (Nat.pow 65 12))
     (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 65 20)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 33)) (Tropic.Pack.spot (Nat.pow 65 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 34)))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) 2) (Tropic.Pack.spot (Nat.pow 65 33)))) q873 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q833 :) :); have q876 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q875) q833 (Tropic.Mag.twoMark q5 q55) :); have q877 := (Tropic.Mag.plus _ _ _ _ q743 _
     (Tropic.Mag.times _ _ _ _ q876 2) :); have q878 := (Tropic.Mag.plus _ _ _ _ q877 _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q32 _
     (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q807) (Tropic.Step.cmp_link _ q12 _ _ q742 q733) (Tropic.Mag.twoMark q5 q55)) _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q37 _
     (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Mag.twoMark q5 q55)) _ (@Tropic.Mag.weak q5 q44 q55 q12 q39 _
     (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q788 (Tropic.Step.cmp_link _ q12 _ _ q222 q225) (Tropic.Mag.twoMark q5 q55)))) :); have q897 := (fun (q792 : Tropic.Promo q5 true q6 q9) =>
     have q841 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q792) q125 :); have q842 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl)
     (Tropic.Step.cost_lb q5 q9) q841 (Tropic.Mag.rootMark q5 q12) :); have q848 := (fun (q839 : Tropic.Cmp q5 q12 q13 q7) => have q840 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl)
     (@Tropic.Mag.forceMark q5 q44 q12 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 q12 _ q104 _ (@Tropic.Mag.weak q5 q44 q12 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q839 q117 (Tropic.Mag.rootMark q5 q12))) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q843 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q840 _ q842) _
     (@Tropic.Mag.plus q5 q44 q12 _ q124 _ (@Tropic.Mag.weak q5 q44 q12 q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q792) q125
     (Tropic.Mag.rootMark q5 q12))) :); have q844 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) _ q843 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q845 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q844 :); have q846 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q100) _ q845 :); have q847 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 35 q41 65 rfl rfl) q114 q54 _ q846 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q847 :) :); have q849 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q848) q117 (Tropic.Mag.twoMark q5 q55) :); have q882 := (fun (q796 : Tropic.Cmp q5 q12 q9 q6) => have q850 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q368 _ q849) _ (@Tropic.Mag.plus q5 q44 q55 _ q381 _ (@Tropic.Mag.weak q5 q44 q55 q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q796 q841
     (Tropic.Mag.twoMark q5 q55))) :); have q851 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q850 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q852 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q838 q851 :); have q853 := (Tropic.Mag.plus _ _ _ _ q835 _ (Tropic.Mag.plus _ _ _ _ q852 _ q388) :); have q854 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.plus q5 q44 q55 _ (Tropic.Mag.ofUnit _ _ q55 _ q100) _ (@Tropic.Mag.strong q5 q44 q55 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q73) _ q853 :);
     have q879 := (Tropic.Mag.plus _ _ _ _ q854 _ (Tropic.Mag.plus _ _ _ _ q855 _ q878) :); have q880 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q879
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q881 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q880 q460) q464 :); (Tropic.Mag.finish _ _ q881 :) :); have q883 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q882 :); have q887 := (fun (q795 : ¬Tropic.Cmp q5 q12 q9 q10) => have q884 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q795 :);
     have q885 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) q883 (Tropic.Pack.spot (Nat.pow 65 37)) q884 :); (Tropic.Lin.finish q5 q44 false q9 true (Tropic.Pack.spot (Nat.pow 65 2))
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q885) 0 q608 q841 :) :); have q888 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q887) q841 :); have q890 := (fun (q794 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) => have q889 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q794 q888 _ (@Tropic.Mag.plus q5 q44 _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q500) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q848) q117 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q10 _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) (Classical.byContradiction q887) q841 (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     (Tropic.Mag.finish _ _ q889 :) :); have q892 := (fun (q793 : Tropic.Cmp q5 (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) q793)
     (Classical.byContradiction q890) :); have q893 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q848) q117 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ _ q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Scale.res G q6)) q841 (Tropic.Mag.rootMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q894 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q893 :); have q895 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q894) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q841 (Tropic.Mag.twoMark q5 (Scale.v G))) _
     (@Tropic.Mag.strong q5 q44 _ q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q882 q125)) :); have q896 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q892 q54 _ q895 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q896 :) :); have q898 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q897 :); have q903 := (fun (q791 : ¬Tropic.Promo q5 true q6 q10) => have q899 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q791 :);
     have q900 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) q898 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 37))) q899 :); have q901 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q44 _ q6 _ q45) _ q900 :); (Tropic.Lin.finish q5 q44 true q6 true (Tropic.Pack.spot (Nat.pow 65 3)) (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 37))))) q901 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q496 :) :); have q904 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q903) :); have q906 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 q44 q175 _ q834) _ (@Tropic.Mag.ofUnit q5 q44 q175 _ (@Tropic.Mag.ofMul q5 q44 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q37 q27 q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206)))) :); have q910 := (Tropic.Mag.plus _ _ _ _ q506 _ (@Tropic.Mag.plus q5 q44 q175 _ q207 _
     (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q828) q831
     (Tropic.Mag.twoMark q5 q175)) _ q226)) :); have q911 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q33 _
     (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q742 q733 (Tropic.Mag.twoMark q5 q175)) _ (@Tropic.Mag.times q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q30 _
     (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q875) q833 (Tropic.Mag.twoMark q5 q175)) 2)) _ (@Tropic.Mag.plus q5 q44 q175 _ q808 _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q37 _
     (Tropic.spot_intro q5 q44 26 q37 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q821 (Tropic.Step.cmp_link _ q12 _ _ q203 q206) (Tropic.Mag.twoMark q5 q175)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q39 _
     (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q788 (Tropic.Step.cmp_link _ q12 _ _ q222 q225) (Tropic.Mag.twoMark q5 q175)))) :); have q915 := (fun (q905 : Tropic.Cmp q5 q12 q13 q7) =>
     have q907 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q838 (@Tropic.Mag.forceMark q5 q44 q175 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _
     (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.ofUnit q5 q44 q175 _ (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q905 q117 (Tropic.Mag.twoMark q5 q175))) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q908 := (Tropic.Mag.plus _ _ _ _ q907 _ (@Tropic.Mag.plus q5 q44 q175 _
     (Tropic.Mag.ofUnit _ _ q175 _ q181) _ (@Tropic.Mag.times q5 q44 q175 _ q185 6)) :); have q909 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.plus q5 q44 q175 _ (Tropic.Mag.ofUnit _ _ q175 _ q100) _
     (@Tropic.Mag.strong q5 q44 q175 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ (@Tropic.Mag.plus q5 q44 q175 _ q176 _ (@Tropic.Mag.ofUnit q5 q44 q175 _ q72))) _ (Tropic.Mag.plus _ _ _ _ q906 _ q908) :);
     have q912 := (Tropic.Mag.plus _ _ _ _ q909 _ (Tropic.Mag.plus _ _ _ _ q910 _ q911) :); have q913 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q912
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q913 q333) :) :); have q916 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q915) q117 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q927 := (fun (q918 : Tropic.Cmp q5 q12 q9 q6) => have q919 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 q44 q55 _ q368 _ (@Tropic.Mag.weak q5 q44 q55 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q915) q117
     (Tropic.Mag.twoMark q5 q55))) _ (@Tropic.Mag.plus q5 q44 q55 _ q381 _ (@Tropic.Mag.weak q5 q44 q55 q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q918
     (@Tropic.Step.cmp_link q5 q12 q13 q9 (Tropic.Step.cost_ub _ _ q915) q117) (Tropic.Mag.twoMark q5 q55))) :); have q920 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q919
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q921 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q838 q920 :);
     have q922 := (Tropic.Mag.plus _ _ _ _ q835 _ (Tropic.Mag.plus _ _ _ _ q921 _ q388) :); have q923 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.plus q5 q44 q55 _ (Tropic.Mag.ofUnit _ _ q55 _ q100) _
     (@Tropic.Mag.strong q5 q44 q55 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q73) _ q922 :); have q924 := (Tropic.Mag.plus _ _ _ _ q923 _ (Tropic.Mag.plus _ _ _ _ q855 _ q878) :);
     have q925 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q924 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q926 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q925 q460) q464 :); (Tropic.Mag.finish _ _ q926 :) :); have q928 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q927 :); have q931 := (Tropic.Step.cmp_link _ q12 _ _
     (Tropic.Step.cost_ub _ _ q915) q117 :); have q933 := (fun (q917 : ¬Tropic.Cmp q5 q12 q9 q10) => have q929 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q917 :);
     have q930 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) q928 (Tropic.Pack.spot (Nat.pow 65 37)) q929 :); (Tropic.Lin.finish q5 q44 false q9 true (Tropic.Pack.spot (Nat.pow 65 2))
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q930) 0 q608 q931 :) :); have q934 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) (Classical.byContradiction q933) q931 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q935 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q101 _ q500) _ (Tropic.Mag.plus _ _ _ _ q916 _ q934) :); have q937 := (fun (q790 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) => have q936 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q790 (Tropic.Step.cmp_link _ q12 _ _ q904 q125) _ q935 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q936 :) :);
     have q939 := (fun (q789 : Tropic.Cmp q5 (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) q789) (Classical.byContradiction q937) :);
     have q940 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.plus q5 q44 _ _ q916 _ (@Tropic.Mag.weak q5 q44 _ _ q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Scale.res G q6)) q931 (Tropic.Mag.rootMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q941 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q940 :); have q942 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q941) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q931 (Tropic.Mag.twoMark q5 (Scale.v G))) _
     (@Tropic.Mag.strong q5 q44 _ q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q927 q125)) :); have q943 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q939 q54 _ q942 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q943 :) :); have q945 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q944 :); have q950 := (fun (q787 : ¬Tropic.Cmp q5 q12 q39 q29) => have q946 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) q787 :);
     have q947 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) q945 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 18))) q946 :); have q948 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q44 _ q39 _
     (@Tropic.Lin.radd q5 q44 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) rfl)) _ q947 :); (Tropic.Lin.finish q5 q44 true q39 true
     (Tropic.Pack.spot (Nat.pow 65 31)) (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.spot (Nat.pow 65 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 18))))) q948 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q546 :) :);
     have q951 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q950) (Tropic.Step.cmp_link _ q12 _ _ q222 q225) :); have q952 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) rfl q951 :); have q953 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 q175 _ (@Tropic.Mag.ofMul q5 q44 q24 _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q17 q27 q682 q206))) _
     (Tropic.Mag.ofUnit _ _ q175 _ q952) :); have q957 := (fun (q955 : Tropic.Good q5 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q950) (Tropic.Step.cmp_link _ q12 _ _ q222 q225)
     (Tropic.Step.prod_right q5 q24 q28 q29 rfl q955) :); have q976 := (fun (q962 : ¬Tropic.Cmp q5 q12 q21 q30) => have q964 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q962 :);
     have q965 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) q964 2 :); have q970 := (fun (q963 : ¬Tropic.Cmp q5 q12 q21 q40) => have q966 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q963 :); have q967 := (Tropic.Lin.plus _ _ _ _ _ q965 (Tropic.Pack.spot (Nat.pow 65 33)) q966 :); have q968 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q396) _ q967 :);
     (Tropic.Lin.finish q5 q44 false q21 true (Tropic.Pack.spot (Nat.pow 65 12)) (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 65 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 20)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 33)) (Tropic.Pack.spot (Nat.pow 65 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 34)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) 2) (Tropic.Pack.spot (Nat.pow 65 33)))) q968 0
     (@Tropic.checked q5 q44 _ 65 rfl rfl) q692 :) :); have q971 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q970) q692 :); have q972 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.times q5 q44 _ _
     (@Tropic.Mag.strong q5 q44 _ q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q962 (Tropic.Step.cmp_z _ _ _ _ q180)) 4) _ (@Tropic.Mag.times q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q21 _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q40 _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) (Classical.byContradiction q970) q692 (Tropic.Mag.twoMark q5 (Scale.v G))) 4)) _
     (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q33 _ (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q32 _ (Tropic.spot_intro q5 q44 30 q32 65 rfl rfl) (Classical.byContradiction q290)
     (Tropic.Step.cmp_link _ q12 _ _ q291 q294) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q698) q225 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q973 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ _ q40 _
     (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 q971) 3) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) q19 _
     (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q33 _
     (Tropic.spot_intro q5 q44 29 q33 65 rfl rfl) q742 q733 (Tropic.Mag.twoMark q5 (Scale.v G))))) _ q972 :); have q974 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q583 _ q757) _ q973 :);
     have q975 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 q971 _ q974 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q975 :) :);
     have q977 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q976) q692 (Tropic.Mag.twoMark q5 q175) :);
     have q978 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl)
     (Classical.byContradiction q687) q690 (Tropic.Mag.twoMark q5 q175)) 2) _ (Tropic.Mag.times _ _ _ _ q977 4) :); have q979 := (Tropic.Mag.plus _ _ _ _ q978 _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.strong q5 q44 q175 q12 q34 _
     (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q944 q733) _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.weak q5 q44 q175 q12 q39 _ (Tropic.spot_intro q5 q44 31 q39 65 rfl rfl) q29 _
     (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) (Classical.byContradiction q950) (Tropic.Step.cmp_link _ q12 _ _ q222 q225) (Tropic.Mag.twoMark q5 q175)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q18 _
     (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q698) q225 (Tropic.Mag.twoMark q5 q175)))) :); have q983 := (fun (q785 : Tropic.Cmp q5 q12 q13 q7) =>
     have q954 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q712 (@Tropic.Mag.forceMark q5 q44 q175 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _
     (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.ofUnit q5 q44 q175 _ (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q785 q117 (Tropic.Mag.twoMark q5 q175))) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q958 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q567 q957 (@Tropic.Mag.forceMark q5 q44 q175 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 q175 _ (@Tropic.Mag.ofUnit q5 q44 q175 _
     (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.weak q5 q44 q175 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q785 q117 (Tropic.Mag.twoMark q5 q175)))
     (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q959 := (Tropic.Mag.plus _ _ _ _ q953 _ (Tropic.Mag.plus _ _ _ _ q954 _ q958) :); have q980 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q786 _ q959) _
     (Tropic.Mag.plus _ _ _ _ q961 _ q979) :); have q981 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q980 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q981 q333) :) :); have q984 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q983) q117
     (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q992 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q729 _ q743) _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.times q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q21 _
     (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q976) q692 (Tropic.Mag.twoMark q5 q55)) 2) _ (@Tropic.Mag.plus q5 q44 q55 _ q591 _
     (@Tropic.Mag.weak q5 q44 q55 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q34 _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q698) q225 (Tropic.Mag.twoMark q5 q55)))) :);
     have q993 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ q571 _ (@Tropic.Mag.plus q5 q44 q55 _ q391 _ (@Tropic.Mag.weak q5 q44 q55 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q682 q206 (Tropic.Mag.twoMark q5 q55)))) _ q992 :); have q996 := (fun (q986 : Tropic.Cmp q5 q12 q9 q6) => have q987 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ q368 _
     (@Tropic.Mag.weak q5 q44 q55 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q983) q117 (Tropic.Mag.twoMark q5 q55))) _
     (@Tropic.Mag.plus q5 q44 q55 _ q381 _ (@Tropic.Mag.weak q5 q44 q55 q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q986 (@Tropic.Step.cmp_link q5 q12 q13 q9
     (Tropic.Step.cost_ub _ _ q983) q117) (Tropic.Mag.twoMark q5 q55))) :); have q988 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q987 (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q989 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q712 q988 :); have q990 := (Tropic.Mag.plus _ _ _ _ q989 _
     (@Tropic.Mag.ofUnit q5 q44 q55 _ q181) :); have q991 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.plus q5 q44 q55 _ (Tropic.Mag.ofUnit _ _ q55 _ q100) _ (@Tropic.Mag.strong q5 q44 q55 q15 q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54)) _ q73) _ (Tropic.Mag.plus _ _ _ _ q709 _ q990) :); have q994 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _
     (Tropic.Mag.plus _ _ _ _ q991 _ q993) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q995 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q994 q460) q464 :); (Tropic.Mag.finish _ _ q995 :) :);
     have q997 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q996 :); have q1000 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_ub _ _ q983) q117 :); have q1002 := (fun
     (q985 : ¬Tropic.Cmp q5 q12 q9 q10) => have q998 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q985 :); have q999 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 3))) q997 (Tropic.Pack.spot (Nat.pow 65 37)) q998 :); (Tropic.Lin.finish q5 q44 false q9 true (Tropic.Pack.spot (Nat.pow 65 2)) (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))
     (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q999) 0 q608 q1000 :) :); have q1003 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl)
     (Classical.byContradiction q1002) q1000 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q1004 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q500) _ (Tropic.Mag.plus _ _ _ _ q984 _ q1003) :); have q1006 := (fun
     (q700 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) => have q1005 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q700
     (Tropic.Step.cmp_link _ q12 _ _ q784 q125) _ q1004 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q1005 :) :); have q1008 := (fun (q699 : Tropic.Cmp q5 (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5
     (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) q699) (Classical.byContradiction q1006) :); have q1009 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _
     (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.plus q5 q44 _ _ q984 _ (@Tropic.Mag.weak q5 q44 _ _ q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G
     (Scale.res G q6)) q1000 (Tropic.Mag.rootMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q1010 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q1009 :);
     have q1011 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q1010) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q1000 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.strong q5 q44 _ q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q996 q125)) :); have q1012 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q1008 q54 _ q1011
     (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q1012 :) :); have q1014 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q44 25 q34 65 rfl rfl) q1013 :); have q1015 := (Tropic.Lin.plus _ _ _ _ _ q697
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25))) q1014 :); have q1019 := (fun (q696 : ¬Tropic.Cmp q5 q12 q18 q29) => have q1016 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) q696 :);
     have q1017 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 18))) q1016 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 32))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q210 q211) :);
     (Tropic.Lin.finish q5 q44 true q18 true (Tropic.Pack.spot (Nat.pow 65 10)) (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 65 25)) (Tropic.Pack.spot (Nat.pow 65 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 32)) (Tropic.Pack.spot (Nat.pow 65 31))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 10))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 32)))))
     (Tropic.Lin.plus _ _ _ _ _ q1015 _ q1017) 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q219 :) :); have q1020 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1019) q225 :); have q1021 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) rfl q1020 :); have q1023 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q234 _
     (@Tropic.Mag.ofUnit q5 q44 q234 _ q693) 2) _ (@Tropic.Mag.ofUnit q5 q44 q234 _ (@Tropic.Mag.ofMul q5 q44 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q17 q27 q682 q206))) :); have q1029 := (fun (q1027 : Tropic.Good q5 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1019) q225
     (Tropic.Step.prod_right q5 q24 q28 q29 rfl q1027) :); have q1032 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70
     (Tropic.Mag.twoMark q5 q234) :); have q1033 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q234 _ (@Tropic.Mag.weak q5 q44 q234 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401 (@Tropic.Step.cost_lb q5 q30)
     (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q5 q234)) 4) _ q1032 :); have q1039 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q101 2) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.times q5 q44 _ _
     (@Tropic.Mag.strong q5 q44 _ q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54) 2) _ q306) :); have q1040 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) rfl (Tropic.Step.cmp_link _ q12 _ _ q682 q206) :); have q1041 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q693 :);
     have q1042 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q1040 :); have q1043 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 _ _ q72) _ (Tropic.Mag.plus _ _ _ _ q1041 _ q1042) :); have q1044 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Ray.energy (Wind d v s))) q225 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q1049 := (fun
     (q1038 : Tropic.Cmp q5 q12 q21 q40) => have q1045 := (Tropic.Mag.plus _ _ _ _ q1044 _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.strong q5 q44 _ _ q40 _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430 (Tropic.Step.cmp_link _ _ _ _ q1038 q692)) _ (@Tropic.Mag.weak q5 q44 _ _ q25 _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl)
     (@Scale.R.mod G _) q712 (Tropic.Mag.rootMark q5 (Scale.v G)))) :); have q1046 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q16 _ (Tropic.spot_intro q5 q44 8 q16 65 rfl rfl) q19 _
     (Tropic.spot_intro q5 q44 11 q19 65 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q682 q206 (Tropic.Mag.twoMark q5 (Scale.v G)))) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q24 _ (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _
     (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q687) q690 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.times q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q21 _
     (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q40 _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q1038 q692 (Tropic.Mag.twoMark q5 (Scale.v G))) 2)) :); have q1047 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1039 _ q1043) _
     (Tropic.Mag.plus _ _ _ _ q1045 _ q1046) :); have q1048 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q430
     (Tropic.Step.cmp_link _ _ _ _ q1038 q692) _ q1047 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q1048 :) :); have q1050 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q44 33 q40 65 rfl rfl) q1049 :); have q1054 := (fun (q1035 : ¬Tropic.Cmp q5 q12 q21 q30) => have q1036 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) q1035 :);
     have q1037 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 20))) q1036 2 :); have q1051 := (Tropic.Lin.plus _ _ _ _ _ q1037 (Tropic.Pack.spot (Nat.pow 65 33)) q1050 :);
     have q1052 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q396) _ q1051 :); (Tropic.Lin.finish q5 q44 false q21 true (Tropic.Pack.spot (Nat.pow 65 12)) (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 65 20)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 33)) (Tropic.Pack.spot (Nat.pow 65 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 34)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 65 20))) 2) (Tropic.Pack.spot (Nat.pow 65 33)))) q1052 0 (@Tropic.checked q5 q44 _ 65 rfl rfl) q692 :) :); have q1055 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q1054) q692 (Tropic.Mag.twoMark q5 q234) :); have q1056 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q234 _ (@Tropic.Mag.weak q5 q44 q234 q12 q24 _
     (Tropic.spot_intro q5 q44 14 q24 65 rfl rfl) q22 _ (Tropic.spot_intro q5 q44 13 q22 65 rfl rfl) (Classical.byContradiction q687) q690 (Tropic.Mag.twoMark q5 q234)) 2) _ (Tropic.Mag.times _ _ _ _ q1055 4) :);
     have q1057 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q234 _ (@Tropic.Mag.weak q5 q44 q234 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q27 _ (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q682 q206
     (Tropic.Mag.twoMark q5 q234)) _ (@Tropic.Mag.weak q5 q44 q234 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl) (Classical.byContradiction q1019) q225
     (Tropic.Mag.twoMark q5 q234))) _ q1056 :); have q1061 := (fun (q1022 : Tropic.Cmp q5 q12 q13 q7) => have q1024 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q712 (@Tropic.Mag.forceMark q5 q44 q234 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 q234 _ (@Tropic.Mag.ofUnit q5 q44 q234 _
     (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.weak q5 q44 q234 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q1022 q117 (Tropic.Mag.twoMark q5 q234)))
     (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q1025 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q44 q234 _ q1021) _ q1024 :); have q1026 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q234 _
     (@Tropic.Mag.strong q5 q44 q234 q15 q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54) _ q626) _ (Tropic.Mag.plus _ _ _ _ q1023 _ q1025) :); have q1030 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q567 q1029 (@Tropic.Mag.forceMark q5 q44 q234 q9 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 q234 _
     (@Tropic.Mag.ofUnit q5 q44 q234 _ (Tropic.Mag.negUnit _ _ _ q100)) _ (@Tropic.Mag.weak q5 q44 q234 q12 q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q1022 q117
     (Tropic.Mag.twoMark q5 q234))) (@Tropic.checked q5 q44 _ 65 rfl rfl)) :); have q1034 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1030 _ q1031) _ q1033 :); have q1058 := (Tropic.Mag.plus _ _ _ _ q1026 _
     (Tropic.Mag.plus _ _ _ _ q1034 _ q1057) :); have q1059 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q1058 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q624 q1059) :) :); have q1062 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q1061) q117
     (Tropic.Mag.twoMark q5 q55) :); have q1068 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) _ _ q401 (@Tropic.Step.cost_lb q5 q30)
     (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q5 q55)) 4) _ q391 :); have q1070 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q17 _ (Tropic.spot_intro q5 q44 9 q17 65 rfl rfl) q27 _
     (Tropic.spot_intro q5 q44 16 q27 65 rfl rfl) q682 q206 (Tropic.Mag.twoMark q5 q55)) _ (@Tropic.Mag.weak q5 q44 q55 q12 q18 _ (Tropic.spot_intro q5 q44 10 q18 65 rfl rfl) q29 _ (Tropic.spot_intro q5 q44 18 q29 65 rfl rfl)
     (Classical.byContradiction q1019) q225 (Tropic.Mag.twoMark q5 q55))) _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.times q5 q44 q55 _ q729 2) _ (@Tropic.Mag.times q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q12 q21 _
     (Tropic.spot_intro q5 q44 12 q21 65 rfl rfl) q30 _ (Tropic.spot_intro q5 q44 20 q30 65 rfl rfl) (Classical.byContradiction q1054) q692 (Tropic.Mag.twoMark q5 q55)) 4)) :); have q1074 := (fun (q47 : Tropic.Cmp q5 q12 q9 q6) =>
     have q1063 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q368 _ q1062) _ (@Tropic.Mag.plus q5 q44 q55 _ q381 _ (@Tropic.Mag.weak q5 q44 q55 q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q6 _
     (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q47 (@Tropic.Step.cmp_link q5 q12 q13 q9 (Tropic.Step.cost_ub _ _ q1061) q117) (Tropic.Mag.twoMark q5 q55))) :); have q1064 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ q1063 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q1065 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q44 15 q25 65 rfl rfl) _ _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q385 q712 q1064 :); have q1066 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q1021) _ q1065 :); have q1067 := (Tropic.Mag.plus _ _ _ _ q74 _
     (Tropic.Mag.plus _ _ _ _ q695 _ q1066) :); have q1069 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q44 q55 _ (@Tropic.Mag.weak q5 q44 q55 q9 q28 _ (Tropic.spot_intro q5 q44 17 q28 65 rfl rfl) q7 _
     (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) q567 q1029 q1064) _ (@Tropic.Mag.times q5 q44 q55 _ q387 4)) _ q1068 :); have q1071 := (Tropic.Mag.plus _ _ _ _ q1067 _ (Tropic.Mag.plus _ _ _ _ q1069 _ q1070) :);
     have q1072 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) _ _ q48 q50 q54 _ q1071 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); have q1073 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q1072 q460) q464 :); (Tropic.Mag.finish _ _ q1073 :) :); have q1075 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q1074 :);
     have q1078 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_ub _ _ q1061) q117 :); have q1080 := (fun (q11 : ¬Tropic.Cmp q5 q12 q9 q10) => have q1076 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) q11 :); have q1077 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) q1075 (Tropic.Pack.spot (Nat.pow 65 37)) q1076 :); (Tropic.Lin.finish q5 q44 false q9 true
     (Tropic.Pack.spot (Nat.pow 65 2)) (@Tropic.spot_intro q5 _ 2 q9 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 37)) (Tropic.Pack.spot (Nat.pow 65 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 65 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Pack.spot (Nat.pow 65 37)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q1077) 0 q608 q1078 :) :);
     have q1081 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1080) q1078 :); have q1083 := (fun (q8 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) => have q1082 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 37 q10 65 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 q7 65 rfl rfl) q8 q1081 _ (@Tropic.Mag.plus q5 q44 _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q500) _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q1061) q117 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ q12 q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q10 _ (Tropic.spot_intro q5 q44 37 q10 65 rfl rfl) (Classical.byContradiction q1080) q1078 (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     (Tropic.Mag.finish _ _ q1082 :) :); have q1085 := (fun (q3 : Tropic.Cmp q5 (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q6) q3)
     (Classical.byContradiction q1083) :); have q1086 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) _ (@Tropic.Mag.plus q5 q44 _ _ q101 _ (@Tropic.Mag.plus q5 q44 _ _ (@Tropic.Mag.weak q5 q44 _ q12 q13 _
     (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) (Tropic.Step.cost_ub _ _ q1061) q117 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q44 _ _ q9 _
     (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q7 _ (Tropic.spot_intro q5 q44 1 q7 65 rfl rfl) (@Scale.R.mod G (Scale.res G q6)) q1078 (Tropic.Mag.rootMark q5 (Scale.v G))))) (@Tropic.checked q5 q44 _ 65 rfl rfl) :);
     have q1087 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) q1086 :); have q1088 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q1087) _ (@Tropic.Mag.plus q5 q44 _ _
     (@Tropic.Mag.weak q5 q44 _ q12 q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q13 _ (Tropic.spot_intro q5 q44 0 q13 65 rfl rfl) (Tropic.Step.cost_lb q5 q9) q1078 (Tropic.Mag.twoMark q5 (Scale.v G))) _
     (@Tropic.Mag.strong q5 q44 _ q12 q6 _ (Tropic.spot_intro q5 q44 3 q6 65 rfl rfl) q9 _ (Tropic.spot_intro q5 q44 2 q9 65 rfl rfl) q1074 q125)) :); have q1089 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 1 _ 65 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 65 rfl rfl) q1085 q54 _ q1088 (@Tropic.checked q5 q44 _ 65 rfl rfl) :); (Tropic.Mag.finish _ _ q1089 :)
   exact Classical.byContradiction q1090)

set_option maxHeartbeats 4000000 in
theorem First.vane (h : d.First) (p : d.Plays) (e : d.Even) (b c s) :
    d.Vane b s ≈ᵣ[jGoal G] d.Vane c s := by
  have test (w) :
      (d.Vane b s).pair (d.Wind w s) =ₐ[jGoal G] (d.Vane c s).pair (d.Wind w s) := by
    have z := (d.Wind_beam w s).fst
    have avg : ravg (fun i => (d.Wind (ipair b i) s).pair (d.Wind w s)) =ₐ[jGoal G]
        ravg (fun i => (d.Wind (ipair c i) s).pair (d.Wind w s)) := by
      refine singleton_avg (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app (legal_Wind d J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2)
                                 (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                 (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) b) J) ‹Plot x›))) (legal_auto s J))) (legal_auto (Wind d w s) J))
        (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app (legal_Wind d J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
              ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
              ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) c) J) ‹Plot x›)))
              (legal_auto s J))) (legal_auto (Wind d w s) J)) (isnd w) (h.wind_pair ..) (h.wind_pair ..) ?_
      intro i ne
      have x (u : Bit) : w ≠ ipair u i := by
        intro eq; apply ne; rw [eq]; simp
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4
       let q2 := Ray.pair (Wind d (ipair b i) s) (Wind d w s)
       let q3 := Ray.pair (Wind d (ipair c i) s) (Wind d w s)
       let q4 := Q 505000000
       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
       let q8 := Tropic.Step.one q7
       have q9 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
       have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Q 509000000) q8) (@Iff.refl _) (Q_gap q9)
       let q11 := Scale.v polish
       have q12 := Tropic.Step.cmp_link q7 q11 (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
       have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
       have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q13)
       let q15 := Scale.R.val (Scale.res G q4)
       let q16 := q4 - q15
       let q17 := Tropic.Step.cost q7 q15
       let q18 := Tropic.Step.cost q7 q11
       let q19 := Scale.R.val (Scale.res G q11)
       have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q21 := Tropic.Op.sub q7 2 q11
       let q22 := Scale.R.val q2 - Scale.R.val q3
       let q23 := q11 - q19
       let q24 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q8) (Tropic.fork q7 2 (fun h => q17) fun h => q15)) (Tropic.fork q7 5
                                          (Tropic.fork q7 4 (fun h => Q 510000000) fun h => q4) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q4) fun h => Q 509000000))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h =>
         Tropic.Step.cost q7 (Q 509000000)) fun h => q18) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q19) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q11) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
         (Tropic.fork q7 15 (fun h => q23) fun h => 2)))) }
       have q25 := Tropic.spot_intro q7 q24 4 (Q 510000000) 15 rfl rfl
       have q26 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
       have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
       have q28 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q27
       have q29 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
       have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q25 q14 q12 _ q28 q29
       have q33 := fun (q31 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q4 true q31)
       let q34 := Tropic.Step.two q7
       have q35 := Tropic.spot_intro q7 q24 6 (Tropic.Step.cost q7 q4) 15 rfl rfl
       have q36 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
       have q37 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q7 q4) q33 q36
       have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q4 _ (@Tropic.spot_intro q7 q24 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q26)) _ q37
       have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl))) _ q38
       have q41 := Tropic.spot_intro q7 q24 7 (Q 509000000) 15 rfl rfl
       have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.marked q7 q24 _ _ _
         (@Tropic.spot_intro q7 q24 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26))) _ (@Tropic.Mag.weak q7 q24 _ q34 _ _ q41 _ _ (@Tropic.spot_intro q7 q24 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q7 _)
         (Tropic.Step.cmp_z _ _ _ _ q10) q36))
       have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q42 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q45 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q5 q12 _ q39
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q44 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q40) q43 :); (Tropic.Mag.finish _ _ q44 :)
       have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q45)
       have q47 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q46
       have q49 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q16 _ (@Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15)))
       have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Op.subRow q7 q11 q19)
       have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
       have q56 := fun (q54 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q54)
       have q57 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (Classical.byContradiction q56)
       have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q57 2
       have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q53) _ q58
       have q63 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
       have q64 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q63)
       have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q25 q14 q12 _ q64 q29
       have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl)
       have q68 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q67)
       have q71 := fun (q69 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
       have q76 := fun (q66 : Tropic.Cmp q7 q34 q18 q8) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q66 q71 (Tropic.Mag.twoMark q7 q4) :);
         have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q68 _ q72) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q74
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :)
       have q77 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q76) q71
       have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q77 (@Tropic.Mag.leftMark q7 _ _ _ q63)
       have q81 := fun (q62 : ¬Tropic.Cmp q7 (Scale.v G) q11 q8) => have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q62 q12 _ q78
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q79) :)
       have q82 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q81)
       have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q23) (@Iff.refl _) q82
       have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _
         (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl)
         (@Tropic.Op.subRow q7 _ q11)))
       have q90 := fun (q86 : Tropic.Cmp q7 q34 q11 q8) => have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ (@Tropic.Mag.plus q7 q24 q4 _ q68 _ (@Tropic.Mag.plus q7 q24 q4 _
         (@Tropic.Mag.weak q7 q24 q4 q34 q18 _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q7 q4)) _
         (@Tropic.Mag.weak q7 q24 q4 q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q86 q77 (Tropic.Mag.twoMark q7 q4)))) (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         have q88 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q88 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :)
       have q91 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q90
       have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q91 2
       have q97 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
       have q99 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 509000000))
       have q100 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q99
       have q103 := fun (q96 : ¬Tropic.Promo q7 true q8 q11) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q96 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 12))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q100 :); (Tropic.Lin.finish q7 q24 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q101) 1
                                                                                                 (@Tropic.checked q7 q24 _ 15 rfl rfl) (Tropic.Step.pos_one q7) :)
       have q104 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103)
       have q106 := fun (q84 : ¬Tropic.Cmp q7 q34 q11 q21) => have q93 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q84 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.spot
         (Nat.pow 15 13)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q85) _ q94 :);
         (Tropic.Lin.finish q7 q24 true q11 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
            (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q95 0
            (@Tropic.checked q7 q24 _ 15 rfl rfl) q104 :)
       have q107 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q77
       have q109 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q67)
       have q110 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl)
       have q111 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q7 (Scale.v G))
       have q115 := fun (q61 : Tropic.Promo q7 true q21 q23) => have q108 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q107 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q7 q24 _ _
         (@Tropic.Mag.weak q7 q24 _ q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) (Classical.byContradiction q106) q77 (Tropic.Mag.twoMark q7 (Scale.v G))) _
         (@Tropic.Mag.weak q7 q24 _ q34 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q23 _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) q107 (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
         have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ q112 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q83 q108 _ q113 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
       have q116 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) q115
       have q120 := fun (q118 : Tropic.Good q7 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q77 (Tropic.Step.sign_zero _ _ q118 q99)
       have q122 := fun (q51 : ¬Tropic.Promo q7 true q21 q19) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) q51 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 11))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q116 :); (Tropic.Lin.finish q7 q24 true q21 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))))
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q117) 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) q120 :)
       have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
       have q124 := Tropic.spot_intro q7 q24 10 (Tropic.Step.cost q7 q19) 15 rfl rfl
       have q125 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q4 q19)
       have q126 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) _ _ q124 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_link _ q34 _ _ q123 q107) q125
       have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q19 _ (@Tropic.spot_intro q7 q24 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _))) _ q126
       have q128 := Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q18 _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl)
         (Tropic.Step.cost_ub _ _ q76) q71 q125) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl)
         (Classical.byContradiction q106) q77 q125) _ (@Tropic.Mag.weak q7 q24 _ q34 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) q123 q107 q125)))
       have q129 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ q128 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q130 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q129
       have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q130 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q133 := @Even.wind _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ e _ _ _ s (x b) (x c)
       have q135 := fun (q132 : Tropic.Cmp q7 q19 q8 q22) => Iff.mp (@Iff.refl _) q133 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q132)
       have q140 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q67)
       have q143 := fun (q141 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q141)
       have q152 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
       have q155 := fun (q150 : Tropic.Promo q7 true q4 q16) => have q151 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q150) q33 :); have q153 := (Tropic.Mag.weak _ _ _ q34 _ _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q150) q33 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q47 q151 _ (Tropic.Mag.plus _ _ _ _ q152 _ q153) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q154 :)
       have q156 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q155
       have q160 := fun (q148 : ¬Tropic.Promo q7 true q4 q15) => have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q148 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 3))) q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q4 _ (@Tropic.Lin.radd q7 q24 q16 _
         (@Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15))) _ q157 :);
         (Tropic.Lin.finish q7 q24 true q4 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
            (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q158 0
            (@Tropic.checked q7 q24 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _))) :)
       have q161 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q160)
       have q162 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_link _ q34 _ _ q161 q33)
         (Tropic.Mag.rootMark q7 q34)
       have q163 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q161 q33 (Tropic.Mag.rootMark q7 q34)
       have q165 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q4 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q166 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
       have q168 := fun (q139 : Tropic.Cmp q7 q34 q17 q8) => have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q139 q143 (Tropic.Mag.rootMark q7 q34) :);
         have q145 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q140 _ q144) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q146 := (Tropic.Mag.marked _ _ _ _ _
         (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) q145 :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q67) _ q146 :); have q164 := (Tropic.Mag.plus _ _ _ _ q147 _ (Tropic.Mag.plus _ _ _ _ q162 _ q163) :);
         have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q165 q12 _ q164 q166 :); (Tropic.Mag.finish _ _ q167 :)
       have q169 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q168) q143 q125
       have q170 := Tropic.Mag.plus _ _ _ _ q169 _ (@Tropic.Mag.marked q7 q24 _ q4 _ q35 (@Tropic.Mag.leftMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _)))
       have q180 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q160)
       have q186 := fun (q1 : ¬AlmostEq (jGoal G) q2 q3) => have q137 := (fun (q136 : ¬Grow (jGoal G) 1 (q2 - q3)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q136) :); have q138 := (@Iff.mp _ (Tropic.Cmp q7 q15 q8 q22) (@RTrop.grow G _ _ _)
         (Classical.byContradiction q137) :); have q176 := (fun (q50 : Tropic.Cmp q7 q34 q15 q4) => have q171 := (Tropic.Mag.plus _ _ _ _ q170 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q4 _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q7 q4) q33 q125) _ (@Tropic.Mag.weak q7 q24 _ q34 q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q50
         (Tropic.Step.cmp_link _ q34 _ _ q161 q33) q125)) :); have q172 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ q171 (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         have q173 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 14 q22 15 rfl rfl) q138 q12 q172 :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 14 q22 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q135 (Tropic.Step.cmp_link _ _ _ _ q138 q12) _ q173 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
         (Tropic.Mag.joinOut _ _ _ _ q131 q174) :) :); have q177 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q176 :); have q182 := (fun (q48 : ¬Tropic.Promo q7 false q15 q16) =>
         have q178 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q48 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q177 (Tropic.Pack.spot
         (Nat.pow 15 0)) q178 :); (Tropic.Lin.finish q7 q24 true q15 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0))))
         (Tropic.Lin.plus _ _ _ _ _ q49 _ q179) 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) q180 :) :); have q183 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q182) :); have q184 := (Tropic.Step.cmp_link _ q34 _ _ q183
         (Tropic.Step.cmp_link _ q34 _ _ q161 q33) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q47 q184 _ (@Tropic.Mag.plus q7 q24 _ _
         (@Tropic.Mag.plus q7 q24 _ _ q109 _ (@Tropic.Mag.scaleLB q7 q24 _ q15 _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q17 _
         (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q168) q143 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q24 _ q34 q15 _
         (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q183 (Tropic.Step.cmp_link _ q34 _ _ q161 q33) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         (Tropic.Mag.finish _ _ q185 :)
       exact Classical.byContradiction q186)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 := Ray.pair (Vane d b s) (Wind d w s)
     let q3 := Ray.pair (Vane d c s) (Wind d w s)
     let q4 := Q 505000000
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q9 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
     have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Q 509000000) q8) (@Iff.refl _) (Q_gap q9)
     let q11 := Scale.v polish
     have q12 := Tropic.Step.cmp_link q7 q11 (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q13)
     let q15 := Scale.R.val (Scale.res G q4)
     let q16 := q4 - q15
     let q17 := Tropic.Step.cost q7 q15
     let q18 := Tropic.Step.cost q7 q11
     let q19 := Scale.R.val (Scale.res G q11)
     have q20 := instHFiniteHFin N
     let q21 := Scale.R.val (ravg fun i => Ray.pair (Wind d (ipair b i) s) (Wind d w s))
     let q22 := Scale.R.val q2 - q21
     let q23 := Scale.R.val q2 - Scale.R.val q3
     have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q25 := Tropic.Op.sub q7 2 q11
     let q26 := Scale.R.val (ravg fun i => Ray.pair (Wind d (ipair c i) s) (Wind d w s))
     let q27 := q21 - q26
     let q28 := Scale.R.val q3 - q26
     let q29 := q11 - q19
     let q30 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q16) (Tropic.fork q7 1 (fun h => q8) fun h => q17)) (Tropic.fork q7 3 (fun h => q15)
                                        (Tropic.fork q7 4 (fun h => Q 510000000) fun h => q4))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q4) (Tropic.fork q7 7 (fun h => Q 509000000) fun h => Tropic.Step.cost q7
                                        (Q 509000000))) (Tropic.fork q7 9 (fun h => q18) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q19) fun h => q19)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q11)
       (Tropic.fork q7 13 (fun h => q22) fun h => q23)) (Tropic.fork q7 15 (fun h => 2) (Tropic.fork q7 16 (fun h => q25) fun h => Scale.R.val q3))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => Scale.R.val q2) (Tropic.fork q7 19
       (fun h => q27) fun h => q26)) (Tropic.fork q7 21 (fun h => q21) (Tropic.fork q7 22 (fun h => q28) fun h => q29)))) }
     have q31 := Tropic.spot_intro q7 q30 4 (Q 510000000) 17 rfl rfl
     have q32 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
     have q33 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
     have q34 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q33
     have q35 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 4))))) 17 rfl rfl
     have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q31 q14 q12 _ q34 q35
     have q39 := fun (q37 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q4 true q37)
     let q40 := Tropic.Step.two q7
     have q41 := Tropic.spot_intro q7 q30 6 (Tropic.Step.cost q7 q4) 17 rfl rfl
     have q42 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
     have q43 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q7 q4) q39 q42
     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q30 _ q4 _ (@Tropic.spot_intro q7 q30 6 _ 17 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q32)) _ q43
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ (@Tropic.Mag.ofOne q7 q30 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl))) _ q44
     have q47 := Tropic.spot_intro q7 q30 7 (Q 509000000) 17 rfl rfl
     have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ (@Tropic.Mag.ofOne q7 q30 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl))) _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.marked q7 q30 _ _ _
       (@Tropic.spot_intro q7 q30 8 _ 17 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32))) _ (@Tropic.Mag.weak q7 q30 _ q40 _ _ q47 _ _ (@Tropic.spot_intro q7 q30 8 _ 17 rfl rfl) (@Tropic.Step.cost_lb q7 _)
       (Tropic.Step.cmp_z _ _ _ _ q10) q42))
     have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q47 q10 q12 _ q48 (@Tropic.checked q7 q30 _ 17 rfl rfl)
     have q51 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) q5 q12 _ q45
       (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q50 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q46) q49 :); (Tropic.Mag.finish _ _ q50 :)
     have q52 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q51)
     have q53 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q52
     have q55 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q16 _ (@Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q15 _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q4 _
       (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) (@Tropic.Op.subRow q7 q4 q15)))
     have q59 := fun (q57 : Tropic.Cmp q7 q19 q8 q28) => Iff.mp (@Iff.refl _) (@Plays.V_pair _ qi1 _ _ _ _ _ p c s z) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q57)
     have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 19 q27 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 20 q26 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 21 q21 17 rfl rfl) (Tropic.Op.subRow q7 q21 q26)
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q23 _ (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 17 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 18 _ 17 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ q61
     have q63 := Tropic.spot_intro q7 q30 18 (Scale.R.val q2) 17 rfl rfl
     have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 13 q22 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 21 q21 17 rfl rfl) _ _ q63 (Tropic.Op.subRow q7 (Scale.R.val q2) q21)
     have q65 := Tropic.Lin.rzPlus _ _ _ q64 _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q28 _ (Tropic.spot_intro q7 q30 22 q28 17 rfl rfl) q26 _ (Tropic.spot_intro q7 q30 20 q26 17 rfl rfl) _ _
       (@Tropic.spot_intro q7 q30 17 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q26)))
     have q66 := Tropic.Lin.ofZero _ _ false q23 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q65)
     have q70 := fun (q68 : Tropic.Cmp q7 q15 q8 q27) => Iff.mp (@Iff.refl _) avg (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q68)
     have q82 := fun (q80 : Tropic.Cmp q7 q19 q8 q22) => Iff.mp (@Iff.refl _) (@Plays.V_pair _ qi1 _ _ _ _ _ p b s z) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q80)
     have q85 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl)
     have q86 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q85)
     have q89 := fun (q87 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q87)
     have q98 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
     have q101 := fun (q96 : Tropic.Promo q7 true q4 q16) => have q97 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q96) q39 :); have q99 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q96) q39 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q53 q97 _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :)
     have q102 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q101
     have q106 := fun (q94 : ¬Tropic.Promo q7 true q4 q15) => have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q94 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 3))) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q30 _ q4 _ (@Tropic.Lin.radd q7 q30 q16 _
       (@Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q15 _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q4 _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) (@Tropic.Op.subRow q7 q4 q15))) _ q103 :);
       (Tropic.Lin.finish q7 q30 true q4 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
          (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) q104 0
          (@Tropic.checked q7 q30 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _))) :)
     have q107 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106)
     have q108 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_link _ q40 _ _ q107 q39) (Tropic.Mag.rootMark q7 q40)
     have q109 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q107 q39 (Tropic.Mag.rootMark q7 q40)
     have q111 := @Iff.mp _ (¬Tropic.Cmp q7 q40 q4 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q112 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) 17 rfl rfl
     have q114 := fun (q84 : Tropic.Cmp q7 q40 q17 q8) => have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q84 q89 (Tropic.Mag.rootMark q7 q40) :);
       have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q86 _ q90) (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q92 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) q91 :); have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q85) _ q92 :); have q110 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) :);
       have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) q111 q12 _ q110 q112 :); (Tropic.Mag.finish _ _ q113 :)
     have q115 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q19 q4)
     have q116 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) (Tropic.Step.cost_ub _ _ q114) q89 q115
     have q117 := Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.marked q7 q30 _ q4 _ q41 (@Tropic.Mag.rightMark q7 _ q19 q4 (@Tropic.Mag.rootMark q7 _)))
     have q124 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 23 q29 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Op.subRow q7 q11 q19)
     have q125 := Tropic.Lin.rzPlus _ _ _ q124 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q30 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
     have q128 := fun (q126 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q126)
     have q129 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (Classical.byContradiction q128)
     have q130 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 1)) q129 2
     have q131 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q125) _ q130
     have q135 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
     have q136 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q135)
     have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q31 q14 q12 _ q136 q35
     have q139 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q30 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
     have q141 := @Iff.mp _ (Tropic.Good q7 true true q25) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 509000000))
     have q142 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q141
     have q145 := fun (q138 : ¬Tropic.Promo q7 true q8 q11) => have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q138 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 12))) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) q142 :); (Tropic.Lin.finish q7 q30 true q8 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot
                                                                                                (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q143) 1
                                                                                                (@Tropic.checked q7 q30 _ 17 rfl rfl) (Tropic.Step.pos_one q7) :)
     have q146 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q145)
     have q147 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q146 q12)
       (@Tropic.Mag.leftMark q7 _ _ _ q135)
     have q150 := fun (q134 : ¬Tropic.Cmp q7 (Scale.v G) q11 q8) => have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q134 q12 _ q147
       (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q148) :)
     have q151 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q150)
     have q152 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q29) (@Iff.refl _) q151
     have q154 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _
       (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
     have q156 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q85)
     have q160 := fun (q158 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q158)
     have q165 := fun (q157 : Tropic.Cmp q7 q40 q18 q8) => have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q157 q160 (Tropic.Mag.twoMark q7 q4) :);
       have q162 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q156 _ q161) (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q163 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _
       (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q162 :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q47 q10 q12 _ q163
       (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q164 :)
     have q166 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Step.cost_ub _ _ q165) q160 (Tropic.Mag.twoMark q7 q4)
     have q172 := fun (q155 : Tropic.Cmp q7 q40 q11 q8) => have q167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q155 (Tropic.Step.cmp_link _ q40 _ _ q146 q12)
       (Tropic.Mag.twoMark q7 q4) :); have q168 := (Tropic.Mag.plus _ _ _ _ q156 _ (Tropic.Mag.plus _ _ _ _ q166 _ q167) :); have q169 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ q168
       (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q170 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q169 :);
       have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q47 q10 q12 _ q170 (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q171 :)
     have q173 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q172
     have q174 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q173 2
     have q178 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q145)
     have q180 := fun (q153 : ¬Tropic.Cmp q7 q40 q11 q25) => have q175 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q153 :); have q176 := (Tropic.Lin.plus _ _ _ _ _ q174 (Tropic.Pack.spot
       (Nat.pow 17 16)) q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q154) _ q176 :);
       (Tropic.Lin.finish q7 q30 true q11 true (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) 2) (Tropic.Pack.spot (Nat.pow 17 16)))) q177 0
          (@Tropic.checked q7 q30 _ 17 rfl rfl) q178 :)
     have q181 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) (Tropic.Step.cmp_link _ q40 _ _ q146 q12)
     have q183 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q85)
     have q184 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl)
     have q187 := fun (q133 : Tropic.Promo q7 true q25 q29) => have q182 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q133) q181 :); have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q183 _ q184) _
       (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q40 q18 _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Step.cost_ub _ _ q165) q160 (Tropic.Mag.twoMark q7
       (Scale.v G))) _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q40 q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) (Classical.byContradiction q180)
       (Tropic.Step.cmp_link _ q40 _ _ q146 q12) (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q30 _ q40 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q29 _ (Tropic.spot_intro q7 q30 23 q29 17 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q133) q181 (Tropic.Mag.twoMark q7 (Scale.v G))))) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 23 q29 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q152 q182 _ q185 (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :)
     have q188 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 23 q29 17 rfl rfl) q187
     have q192 := fun (q190 : Tropic.Good q7 true false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) (Tropic.Step.cmp_link _ q40 _ _ q146 q12) (Tropic.Step.sign_zero _ _ q190 q141)
     have q194 := fun (q123 : ¬Tropic.Promo q7 true q25 q19) => have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) q123 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 11))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))) q188 :); (Tropic.Lin.finish q7 q30 true q25 false (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 23)) (Tropic.Pack.spot (Nat.pow 17 11)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))))
                                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))))) (Tropic.Lin.plus _ _ _ _ _ q131 _ q189) 0 (@Tropic.checked q7 q30 _ 17 rfl rfl) q192 :)
     have q195 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q194)
     have q196 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 10 _ 17 rfl rfl) (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_link _ q40 _ _ q195 q181) q115
     have q197 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q30 _ q19 _ (@Tropic.spot_intro q7 q30 10 _ 17 rfl rfl) (@Tropic.Mag.leftMark q7 _ q19 q4 (@Tropic.Mag.rootMark q7 _))) _ q196
     have q200 := fun (q198 : ¬Tropic.Cmp q7 q40 q11 q19) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q30 q40 q40 q19 _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q198
       (Tropic.Step.cmp_link _ q40 _ _ q195 q181) _ (@Tropic.Mag.plus q7 q30 q40 _ (@Tropic.Mag.weak q7 q30 q40 q40 q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl)
       (Classical.byContradiction q180) (Tropic.Step.cmp_link _ q40 _ _ q146 q12) (Tropic.Mag.rootMark q7 q40)) _ (@Tropic.Mag.weak q7 q30 q40 q40 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q19 _
       (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) q195 q181 (Tropic.Mag.rootMark q7 q40))) (@Tropic.checked q7 q30 _ 17 rfl rfl))
     have q201 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) (Classical.byContradiction q200) (Tropic.Step.cmp_link _ q40 _ _ q146 q12) q115
     have q202 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q30 _ q40 q18 _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Step.cost_ub _ _ q165) q160 q115) _ q201
     have q203 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q197 _ q202) (@Tropic.checked q7 q30 _ 17 rfl rfl)
     have q204 := Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q203
     have q205 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q47 q10 q12 _ q204 (@Tropic.checked q7 q30 _ 17 rfl rfl)
     have q220 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q106)
     have q226 := fun (q1 : ¬AlmostEq (jGoal G) q2 q3) => have q72 := (fun (q71 : ¬Grow (jGoal G) 1 (q2 - q3)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q71) :); have q73 := (@Iff.mp _ (Tropic.Cmp q7 q15 q8 q23) (@RTrop.grow G _ _ _)
       (Classical.byContradiction q72) :); have q76 := (fun (q67 : Tropic.Cmp q7 q40 q23 q27) => have q74 := (Tropic.Step.cmp_link _ _ _ _ q67 (Tropic.Step.cmp_link _ _ _ _ q73 q12) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q30 19 q27 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q70 q74 _ (@Tropic.Mag.plus q7 q30 q15 _ (@Tropic.Mag.weak q7 q30 q15 q15 q8 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q23 _
       (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q73 q12 (@Tropic.Mag.rootMark q7 q15)) _ (@Tropic.Mag.weak q7 q30 q15 q40 q23 _ (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q27 _ (Tropic.spot_intro q7 q30 19 q27 17 rfl rfl) q67
       (Tropic.Step.cmp_link _ _ _ _ q73 q12) (@Tropic.Mag.twoMark q7 q15))) (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q7 q30 19 q27 17 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))) q77 :); have q216 := (fun (q56 : Tropic.Cmp q7 q40 q15 q4) =>
       have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q40 q4 _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q7 q4) q39 q115) _
       (@Tropic.Mag.weak q7 q30 _ q40 q15 _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q4 _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) q56 (Tropic.Step.cmp_link _ q40 _ _ q107 q39) q115)) :); have q119 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) _ q118 (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q73 q12 q119 :); have q207 := (fun (q79 : Tropic.Cmp q7 q40 q23 q22) => have q83 := (Tropic.Step.cmp_link _ _ _ _ q79 (Tropic.Step.cmp_link _ _ _ _ q73 q12) :);
       have q121 := (Tropic.Mag.plus _ _ _ _ q120 _ (@Tropic.Mag.weak q7 q30 _ q40 q23 _ (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q22 _ (Tropic.spot_intro q7 q30 13 q22 17 rfl rfl) q79 (Tropic.Step.cmp_link _ _ _ _ q73 q12) q115) :);
       have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 13 q22 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q82 q83 _ q121 (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q122 q205) :) :); have q208 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q30 13 q22 17 rfl rfl) q207 :); have q212 := (fun (q60 : ¬Tropic.Cmp q7 q40 q23 q28) =>
       have q209 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q30 22 q28 17 rfl rfl) q60 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) q208 (Tropic.Pack.spot
       (Nat.pow 17 22)) q209 :); (Tropic.Lin.finish q7 q30 false q23 true (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 17 19)) (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot
       (Nat.pow 17 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 22)) (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 17))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.spot (Nat.pow 17 22)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q210) 0
       (@Tropic.checked q7 q30 _ 17 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q73 q12) :) :); have q213 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q212) (Tropic.Step.cmp_link _ _ _ _ q73 q12) :);
       have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 22 q28 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q59 q213 _ (@Tropic.Mag.plus q7 q30 _ _ q120 _ (@Tropic.Mag.weak q7 q30 _ q40 q23 _
       (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q28 _ (Tropic.spot_intro q7 q30 22 q28 17 rfl rfl) (Classical.byContradiction q212) (Tropic.Step.cmp_link _ _ _ _ q73 q12) q115)) (@Tropic.checked q7 q30 _ 17 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q214 q205) :) :); have q217 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) q216 :); have q222 := (fun (q54 : ¬Tropic.Promo q7 false q15 q16) =>
       have q218 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q54 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q217 (Tropic.Pack.spot
       (Nat.pow 17 0)) q218 :); (Tropic.Lin.finish q7 q30 true q15 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 0))))
       (Tropic.Lin.plus _ _ _ _ _ q55 _ q219) 0 (@Tropic.checked q7 q30 _ 17 rfl rfl) q220 :) :); have q223 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q222) :); have q224 := (Tropic.Step.cmp_link _ q40 _ _ q223
       (Tropic.Step.cmp_link _ q40 _ _ q107 q39) :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q53 q224 _ (@Tropic.Mag.plus q7 q30 _ _
       (@Tropic.Mag.plus q7 q30 _ _ q183 _ (@Tropic.Mag.scaleLB q7 q30 _ q15 _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl))) _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q40 q17 _
       (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) q15 _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) (Tropic.Step.cost_ub _ _ q114) q89 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q30 _ q40 q15 _
       (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q16 _ (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q223 (Tropic.Step.cmp_link _ q40 _ _ q107 q39) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q30 _ 17 rfl rfl) :);
       (Tropic.Mag.finish _ _ q225 :)
     exact Classical.byContradiction q226)
  have dual (a : Bit) :
      (d.Vane a s).pair (d.Vane b s) =ₐ[jGoal G] (d.Vane a s).pair (d.Vane c s) := by
    have avg : ravg (fun i => (d.Wind (ipair a i) s).pair (d.Vane b s)) =ₐ[jGoal G]
        ravg (fun i => (d.Wind (ipair a i) s).pair (d.Vane c s)) := by
      (suffices q0 : ∀ (i : NSA.Obj.El Bank), AlmostEq (jGoal G) (Ray.pair (Wind d (ipair a i) s) (Vane d b s)) (Ray.pair (Wind d (ipair a i) s) (Vane d c s)) from (by
          rename_i qi1 qi2 qi3 qi4
          set_option backward.isDefEq.respectTransparency false in
          have q6 := instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
          let q7 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) a
          have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Bank) (q3 : Plot q2) => have q5 := (fun (q4 : NSA.Obj.El q1.obj) => @ipair._proof_1 Bit Bank a (q2 q4) :); have q8 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
            (@legal_auto _ _ _ q6 q7 q1) q3 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_Wind _ qi1 κ C (room Ω pos) d q1) (fun i => ipair a (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q5 q8) :); have q10 := (Plot.app q9
            (@legal_auto _ _ _ (instAllLegalEl Bit) s q1) :); have q11 := (Plot.app (@Ray.legal_pair G κ C (room Ω pos) q1) q10 :); have q12 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room Ω pos)) (Vane d b s) q1 :);
            (Plot.app q11 q12 :)
          have q14 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair (Wind d
            (ipair a i) s) (Vane d b s)) q13
          have q15 := instHFiniteHFin N
          let q16 := HDist.measure (HDist.unif Bank)
          have q17 := @Scale.Small.testable _ _ (@instSmallBankOfDeep _ qi1)
          have q18 := @HMeasure.slim_of_testable _ q16 q17
          have q19 := @instModMassMeasure Bank G (HDist.unif Bank)
          have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q16) (fun i => Ray.pair (Wind d (ipair a i) s) (Vane d b s)) q14
          have q31 := fun (q21 : Probe) (q22 : NSA.Obj.El q21.obj → NSA.Obj.El Bank) (q23 : Plot q22) => have q25 := (fun (q24 : NSA.Obj.El q21.obj) => @ipair._proof_1 Bit Bank a (q22 q24) :); have q26 := (Transfer.Prog.plot_push _
            (fun ρ => ρ.1.2) (@legal_auto _ _ _ q6 q7 q21) q23 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_Wind _ qi1 κ C (room Ω pos) d q21) (fun i => ipair a (q22 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q26) :);
            have q28 := (Plot.app q27 (@legal_auto _ _ _ (instAllLegalEl Bit) s q21) :); have q29 := (Plot.app (@Ray.legal_pair G κ C (room Ω pos) q21) q28 :); have q30 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room Ω pos))
            (Vane d c s) q21 :); (Plot.app q29 q30 :)
          have q32 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair (Wind d
            (ipair a i) s) (Vane d c s)) q31
          have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) ravg (instSummatorRElReval q16) (fun i => Ray.pair (Wind d (ipair a i) s) (Vane d c s)) q32
          have q34 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (jGoal G) 1
          have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q18 q19 _ (@instSupportSupp Bank q16)
          have q36 := @Scale.instIsStrictOrderedRingR G
          have q37 := @instDisplayRElRexpectOfNat _ G _ q18
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay ravg false (jGoal G)) _ _ _ _ q20 q33 q34 q0)); intro i
      rw [Ray.pair_comm,Ray.pair_comm _ (d.Vane c s)]
      exact test _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 := Ray.pair (Vane d a s) (Vane d b s)
     let q3 := Ray.pair (Vane d a s) (Vane d c s)
     let q4 := Q 505000000
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q9 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
     have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Q 509000000) q8) (@Iff.refl _) (Q_gap q9)
     let q11 := Scale.v polish
     have q12 := Tropic.Step.cmp_link q7 q11 (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q13)
     let q15 := Scale.R.val (Scale.res G q4)
     let q16 := q4 - q15
     let q17 := Tropic.Step.cost q7 q15
     let q18 := Tropic.Step.cost q7 q11
     let q19 := Scale.R.val (Scale.res G q11)
     have q20 := instHFiniteHFin N
     let q21 := Scale.R.val (ravg fun i => Ray.pair (Wind d (ipair a i) s) (Vane d b s))
     let q22 := Scale.R.val q2 - q21
     let q23 := Scale.R.val q2 - Scale.R.val q3
     have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q25 := Tropic.Op.sub q7 2 q11
     let q26 := Scale.R.val (ravg fun i => Ray.pair (Wind d (ipair a i) s) (Vane d c s))
     let q27 := q21 - q26
     let q28 := Scale.R.val q3 - q26
     let q29 := q11 - q19
     let q30 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q16) (Tropic.fork q7 1 (fun h => q8) fun h => q17)) (Tropic.fork q7 3 (fun h => q15)
                                        (Tropic.fork q7 4 (fun h => Q 510000000) fun h => q4))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q4) (Tropic.fork q7 7 (fun h => Q 509000000) fun h => Tropic.Step.cost q7
                                        (Q 509000000))) (Tropic.fork q7 9 (fun h => q18) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q19) fun h => q19)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q11)
       (Tropic.fork q7 13 (fun h => q22) fun h => q23)) (Tropic.fork q7 15 (fun h => 2) (Tropic.fork q7 16 (fun h => q25) fun h => Scale.R.val q3))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => Scale.R.val q2) (Tropic.fork q7 19
       (fun h => q27) fun h => q26)) (Tropic.fork q7 21 (fun h => q21) (Tropic.fork q7 22 (fun h => q28) fun h => q29)))) }
     have q31 := Tropic.spot_intro q7 q30 4 (Q 510000000) 17 rfl rfl
     have q32 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
     have q33 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
     have q34 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q33
     have q35 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 4))))) 17 rfl rfl
     have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q31 q14 q12 _ q34 q35
     have q39 := fun (q37 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q4 true q37)
     let q40 := Tropic.Step.two q7
     have q41 := Tropic.spot_intro q7 q30 6 (Tropic.Step.cost q7 q4) 17 rfl rfl
     have q42 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
     have q43 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q7 q4) q39 q42
     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q30 _ q4 _ (@Tropic.spot_intro q7 q30 6 _ 17 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q32)) _ q43
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ (@Tropic.Mag.ofOne q7 q30 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl))) _ q44
     have q47 := Tropic.spot_intro q7 q30 7 (Q 509000000) 17 rfl rfl
     have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q30 _ _ (@Tropic.Mag.ofOne q7 q30 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl))) _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.marked q7 q30 _ _ _
       (@Tropic.spot_intro q7 q30 8 _ 17 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32))) _ (@Tropic.Mag.weak q7 q30 _ q40 _ _ q47 _ _ (@Tropic.spot_intro q7 q30 8 _ 17 rfl rfl) (@Tropic.Step.cost_lb q7 _)
       (Tropic.Step.cmp_z _ _ _ _ q10) q42))
     have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q47 q10 q12 _ q48 (@Tropic.checked q7 q30 _ 17 rfl rfl)
     have q51 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) q5 q12 _ q45
       (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q50 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q46) q49 :); (Tropic.Mag.finish _ _ q50 :)
     have q52 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q51)
     have q53 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q52
     have q55 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q16 _ (@Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q15 _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q4 _
       (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) (@Tropic.Op.subRow q7 q4 q15)))
     have q58 := Bay.Beam.fst (@Vane_beam _ qi1 κ C (room Ω pos) d c s)
     have q60 := fun (q57 : Tropic.Cmp q7 q19 q8 q28) => Iff.mp (@Iff.refl _) (@Plays.V_pair _ qi1 _ _ _ _ _ p a s q58) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q57)
     have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 19 q27 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 20 q26 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 21 q21 17 rfl rfl) (Tropic.Op.subRow q7 q21 q26)
     have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q23 _ (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 17 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 18 _ 17 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ q62
     have q64 := Tropic.spot_intro q7 q30 18 (Scale.R.val q2) 17 rfl rfl
     have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 13 q22 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 21 q21 17 rfl rfl) _ _ q64 (Tropic.Op.subRow q7 (Scale.R.val q2) q21)
     have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q28 _ (Tropic.spot_intro q7 q30 22 q28 17 rfl rfl) q26 _ (Tropic.spot_intro q7 q30 20 q26 17 rfl rfl) _ _
       (@Tropic.spot_intro q7 q30 17 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q26)))
     have q67 := Tropic.Lin.ofZero _ _ false q23 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q66)
     have q71 := fun (q69 : Tropic.Cmp q7 q15 q8 q27) => Iff.mp (@Iff.refl _) avg (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q69)
     have q82 := Bay.Beam.fst (@Vane_beam _ qi1 κ C (room Ω pos) d b s)
     have q84 := fun (q81 : Tropic.Cmp q7 q19 q8 q22) => Iff.mp (@Iff.refl _) (@Plays.V_pair _ qi1 _ _ _ _ _ p a s q82) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q81)
     have q87 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl)
     have q88 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q87)
     have q91 := fun (q89 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q89)
     have q100 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
     have q103 := fun (q98 : Tropic.Promo q7 true q4 q16) => have q99 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q98) q39 :); have q101 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q98) q39 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q53 q99 _ (Tropic.Mag.plus _ _ _ _ q100 _ q101) (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :)
     have q104 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q103
     have q108 := fun (q96 : ¬Tropic.Promo q7 true q4 q15) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q96 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 3))) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q30 _ q4 _ (@Tropic.Lin.radd q7 q30 q16 _
       (@Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q15 _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q4 _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) (@Tropic.Op.subRow q7 q4 q15))) _ q105 :);
       (Tropic.Lin.finish q7 q30 true q4 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
          (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) q106 0
          (@Tropic.checked q7 q30 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _))) :)
     have q109 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108)
     have q110 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_link _ q40 _ _ q109 q39) (Tropic.Mag.rootMark q7 q40)
     have q111 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q109 q39 (Tropic.Mag.rootMark q7 q40)
     have q113 := @Iff.mp _ (¬Tropic.Cmp q7 q40 q4 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q114 := Tropic.checked q7 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) 17 rfl rfl
     have q116 := fun (q86 : Tropic.Cmp q7 q40 q17 q8) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q86 q91 (Tropic.Mag.rootMark q7 q40) :);
       have q93 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q88 _ q92) (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q94 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q87) _ q94 :); have q112 := (Tropic.Mag.plus _ _ _ _ q95 _ (Tropic.Mag.plus _ _ _ _ q110 _ q111) :);
       have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) q113 q12 _ q112 q114 :); (Tropic.Mag.finish _ _ q115 :)
     have q117 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q19 q4)
     have q118 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) (Tropic.Step.cost_ub _ _ q116) q91 q117
     have q119 := Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.marked q7 q30 _ q4 _ q41 (@Tropic.Mag.rightMark q7 _ q19 q4 (@Tropic.Mag.rootMark q7 _)))
     have q126 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q30 23 q29 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Op.subRow q7 q11 q19)
     have q127 := Tropic.Lin.rzPlus _ _ _ q126 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q30 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
     have q130 := fun (q128 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q128)
     have q131 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (Classical.byContradiction q130)
     have q132 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 1)) q131 2
     have q133 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q127) _ q132
     have q137 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
     have q138 := Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q137)
     have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q31 q14 q12 _ q138 q35
     have q141 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q30 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
     have q143 := @Iff.mp _ (Tropic.Good q7 true true q25) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 509000000))
     have q144 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q143
     have q147 := fun (q140 : ¬Tropic.Promo q7 true q8 q11) => have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q140 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 12))) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) q144 :); (Tropic.Lin.finish q7 q30 true q8 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot
                                                                                                (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))))) (Tropic.Lin.plus _ _ _ _ _ q141 _ q145) 1
                                                                                                (@Tropic.checked q7 q30 _ 17 rfl rfl) (Tropic.Step.pos_one q7) :)
     have q148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147)
     have q149 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q148 q12)
       (@Tropic.Mag.leftMark q7 _ _ _ q137)
     have q152 := fun (q136 : ¬Tropic.Cmp q7 (Scale.v G) q11 q8) => have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q136 q12 _ q149
       (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q150) :)
     have q153 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q152)
     have q154 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q29) (@Iff.refl _) q153
     have q156 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.rscale q7 q30 _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _
       (@Tropic.Lin.rzNeg q7 q30 _ (@Tropic.Lin.radd q7 q30 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 15 _ 17 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
     have q158 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q87)
     have q162 := fun (q160 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q160)
     have q167 := fun (q159 : Tropic.Cmp q7 q40 q18 q8) => have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q159 q162 (Tropic.Mag.twoMark q7 q4) :);
       have q164 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q158 _ q163) (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q165 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _
       (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q164 :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q47 q10 q12 _ q165
       (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q166 :)
     have q168 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Step.cost_ub _ _ q167) q162 (Tropic.Mag.twoMark q7 q4)
     have q174 := fun (q157 : Tropic.Cmp q7 q40 q11 q8) => have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q157 (Tropic.Step.cmp_link _ q40 _ _ q148 q12)
       (Tropic.Mag.twoMark q7 q4) :); have q170 := (Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q168 _ q169) :); have q171 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ q170
       (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q172 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q171 :);
       have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q47 q10 q12 _ q172 (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q173 :)
     have q175 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q174
     have q176 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q175 2
     have q180 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q147)
     have q182 := fun (q155 : ¬Tropic.Cmp q7 q40 q11 q25) => have q177 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q155 :); have q178 := (Tropic.Lin.plus _ _ _ _ _ q176 (Tropic.Pack.spot
       (Nat.pow 17 16)) q177 :); have q179 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q156) _ q178 :);
       (Tropic.Lin.finish q7 q30 true q11 true (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) 2) (Tropic.Pack.spot (Nat.pow 17 16)))) q179 0
          (@Tropic.checked q7 q30 _ 17 rfl rfl) q180 :)
     have q183 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q182) (Tropic.Step.cmp_link _ q40 _ _ q148 q12)
     have q185 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q87)
     have q186 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl)
     have q189 := fun (q135 : Tropic.Promo q7 true q25 q29) => have q184 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q135) q183 :); have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q185 _ q186) _
       (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q40 q18 _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Step.cost_ub _ _ q167) q162 (Tropic.Mag.twoMark q7
       (Scale.v G))) _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q40 q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) (Classical.byContradiction q182)
       (Tropic.Step.cmp_link _ q40 _ _ q148 q12) (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q30 _ q40 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q29 _ (Tropic.spot_intro q7 q30 23 q29 17 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q135) q183 (Tropic.Mag.twoMark q7 (Scale.v G))))) :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 23 q29 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q154 q184 _ q187 (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q188 :)
     have q190 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 23 q29 17 rfl rfl) q189
     have q194 := fun (q192 : Tropic.Good q7 true false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q182) (Tropic.Step.cmp_link _ q40 _ _ q148 q12) (Tropic.Step.sign_zero _ _ q192 q143)
     have q196 := fun (q125 : ¬Tropic.Promo q7 true q25 q19) => have q134 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) q125 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 11))) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))) q190 :); (Tropic.Lin.finish q7 q30 true q25 false (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 23)) (Tropic.Pack.spot (Nat.pow 17 11)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                (Nat.pow 17 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))))
                                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))))) (Tropic.Lin.plus _ _ _ _ _ q133 _ q191) 0 (@Tropic.checked q7 q30 _ 17 rfl rfl) q194 :)
     have q197 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q196)
     have q198 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q30 10 _ 17 rfl rfl) (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_link _ q40 _ _ q197 q183) q117
     have q199 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q30 _ q19 _ (@Tropic.spot_intro q7 q30 10 _ 17 rfl rfl) (@Tropic.Mag.leftMark q7 _ q19 q4 (@Tropic.Mag.rootMark q7 _))) _ q198
     have q202 := fun (q200 : ¬Tropic.Cmp q7 q40 q11 q19) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q30 q40 q40 q19 _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q200
       (Tropic.Step.cmp_link _ q40 _ _ q197 q183) _ (@Tropic.Mag.plus q7 q30 q40 _ (@Tropic.Mag.weak q7 q30 q40 q40 q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl)
       (Classical.byContradiction q182) (Tropic.Step.cmp_link _ q40 _ _ q148 q12) (Tropic.Mag.rootMark q7 q40)) _ (@Tropic.Mag.weak q7 q30 q40 q40 q25 _ (Tropic.spot_intro q7 q30 16 q25 17 rfl rfl) q19 _
       (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) q197 q183 (Tropic.Mag.rootMark q7 q40))) (@Tropic.checked q7 q30 _ 17 rfl rfl))
     have q203 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 11 q19 17 rfl rfl) (Classical.byContradiction q202) (Tropic.Step.cmp_link _ q40 _ _ q148 q12) q117
     have q204 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q30 _ q40 q18 _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q30 12 q11 17 rfl rfl) (Tropic.Step.cost_ub _ _ q167) q162 q117) _ q203
     have q205 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q30 9 q18 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q199 _ q204) (@Tropic.checked q7 q30 _ 17 rfl rfl)
     have q206 := Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q205
     have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _ q47 q10 q12 _ q206 (@Tropic.checked q7 q30 _ 17 rfl rfl)
     have q222 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q108)
     have q228 := fun (q1 : ¬AlmostEq (jGoal G) q2 q3) => have q73 := (fun (q72 : ¬Grow (jGoal G) 1 (q2 - q3)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q72) :); have q74 := (@Iff.mp _ (Tropic.Cmp q7 q15 q8 q23) (@RTrop.grow G _ _ _)
       (Classical.byContradiction q73) :); have q77 := (fun (q68 : Tropic.Cmp q7 q40 q23 q27) => have q75 := (Tropic.Step.cmp_link _ _ _ _ q68 (Tropic.Step.cmp_link _ _ _ _ q74 q12) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q30 19 q27 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q71 q75 _ (@Tropic.Mag.plus q7 q30 q15 _ (@Tropic.Mag.weak q7 q30 q15 q15 q8 _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q23 _
       (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q74 q12 (@Tropic.Mag.rootMark q7 q15)) _ (@Tropic.Mag.weak q7 q30 q15 q40 q23 _ (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q27 _ (Tropic.spot_intro q7 q30 19 q27 17 rfl rfl) q68
       (Tropic.Step.cmp_link _ _ _ _ q74 q12) (@Tropic.Mag.twoMark q7 q15))) (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q7 q30 19 q27 17 rfl rfl) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))) q78 :); have q218 := (fun (q56 : Tropic.Cmp q7 q40 q15 q4) =>
       have q120 := (Tropic.Mag.plus _ _ _ _ q119 _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q40 q4 _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q7 q4) q39 q117) _
       (@Tropic.Mag.weak q7 q30 _ q40 q15 _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q4 _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) q56 (Tropic.Step.cmp_link _ q40 _ _ q109 q39) q117)) :); have q121 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) _ q120 (@Tropic.checked q7 q30 _ 17 rfl rfl) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q74 q12 q121 :); have q209 := (fun (q80 : Tropic.Cmp q7 q40 q23 q22) => have q85 := (Tropic.Step.cmp_link _ _ _ _ q80 (Tropic.Step.cmp_link _ _ _ _ q74 q12) :);
       have q123 := (Tropic.Mag.plus _ _ _ _ q122 _ (@Tropic.Mag.weak q7 q30 _ q40 q23 _ (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q22 _ (Tropic.spot_intro q7 q30 13 q22 17 rfl rfl) q80 (Tropic.Step.cmp_link _ _ _ _ q74 q12) q117) :);
       have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 13 q22 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q84 q85 _ q123 (@Tropic.checked q7 q30 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q124 q207) :) :); have q210 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q30 13 q22 17 rfl rfl) q209 :); have q214 := (fun (q61 : ¬Tropic.Cmp q7 q40 q23 q28) =>
       have q211 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q30 22 q28 17 rfl rfl) q61 :); have q212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) q210 (Tropic.Pack.spot
       (Nat.pow 17 22)) q211 :); (Tropic.Lin.finish q7 q30 false q23 true (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 17 19)) (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot
       (Nat.pow 17 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 22)) (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 17))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.spot (Nat.pow 17 22)))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q212) 0
       (@Tropic.checked q7 q30 _ 17 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q74 q12) :) :); have q215 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q214) (Tropic.Step.cmp_link _ _ _ _ q74 q12) :);
       have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q30 22 q28 17 rfl rfl) _ _ (Tropic.spot_intro q7 q30 1 q8 17 rfl rfl) q60 q215 _ (@Tropic.Mag.plus q7 q30 _ _ q122 _ (@Tropic.Mag.weak q7 q30 _ q40 q23 _
       (Tropic.spot_intro q7 q30 14 q23 17 rfl rfl) q28 _ (Tropic.spot_intro q7 q30 22 q28 17 rfl rfl) (Classical.byContradiction q214) (Tropic.Step.cmp_link _ _ _ _ q74 q12) q117)) (@Tropic.checked q7 q30 _ 17 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q216 q207) :) :); have q219 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q30 5 q4 17 rfl rfl) q218 :); have q224 := (fun (q54 : ¬Tropic.Promo q7 false q15 q16) =>
       have q220 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q54 :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q219 (Tropic.Pack.spot
       (Nat.pow 17 0)) q220 :); (Tropic.Lin.finish q7 q30 true q15 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 0))))
       (Tropic.Lin.plus _ _ _ _ _ q55 _ q221) 0 (@Tropic.checked q7 q30 _ 17 rfl rfl) q222 :) :); have q225 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q224) :); have q226 := (Tropic.Step.cmp_link _ q40 _ _ q225
       (Tropic.Step.cmp_link _ q40 _ _ q109 q39) :); have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q53 q226 _ (@Tropic.Mag.plus q7 q30 _ _
       (@Tropic.Mag.plus q7 q30 _ _ q185 _ (@Tropic.Mag.scaleLB q7 q30 _ q15 _ (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl))) _ (@Tropic.Mag.plus q7 q30 _ _ (@Tropic.Mag.weak q7 q30 _ q40 q17 _
       (Tropic.spot_intro q7 q30 2 q17 17 rfl rfl) q15 _ (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) (Tropic.Step.cost_ub _ _ q116) q91 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q30 _ q40 q15 _
       (Tropic.spot_intro q7 q30 3 q15 17 rfl rfl) q16 _ (Tropic.spot_intro q7 q30 0 q16 17 rfl rfl) q225 (Tropic.Step.cmp_link _ q40 _ _ q109 q39) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q30 _ 17 rfl rfl) :);
       (Tropic.Mag.finish _ _ q227 :)
     exact Classical.byContradiction q228)
  rw [Ray.Near,Ray.d2_formula]
  unfold Ray.energy; (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2 qi3 qi4
                      let q2 := Vane d b s
                      let q3 := Vane d c s
                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q5 := Ray.pair q2 q2 + Ray.pair q3 q3 - 2 * Ray.pair q2 q3
                      have q6 := @Scale.instIsStrictOrderedRingR G
                      let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
                      let q8 := Scale.res G (Q 505000000)
                      let q9 := Tropic.Step.one q7
                      let q10 := Ray.pair q3 q2 - Ray.pair q3 q3
                      have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (dual c)
                      let q13 := Tropic.Step.two q7
                      let q14 := Ray.pair q2 q2 - Ray.pair q2 q3
                      have q15 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2)
                                                            fun h => Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3))
                        (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) 6 (2 * Ray.pair q2 q3) 23 rfl rfl
                      have q16 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2)
                                                            fun h => Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3))
                        (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) 7 (Ray.pair q2 q3) 23 rfl rfl
                      have q17 := Tropic.Op.scaleMul q7 2 (Ray.pair q2 q3) (2 * Ray.pair q2 q3) 1 2 rfl (Tropic.Op.castRow q7 2)
                      have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ q5 _ (@Tropic.spot_intro q7 _ 2 q5 23 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q7 _ 5 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                      have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ q17) _ q18
                      have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 3 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 23 rfl rfl) rfl) _ q19
                      have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q10 _ (@Tropic.spot_intro q7 _ 0 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 23 rfl rfl) _ _
                        (@Tropic.spot_intro q7 _ 9 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 10 _ 23 rfl rfl) _ _
                        (@Tropic.spot_intro q7 _ 9 _ 23 rfl rfl) _ _ q16 (@Tropic.Op.subRow q7 _ _)))
                      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ q14 _ (@Tropic.spot_intro q7 _ 8 q14 23 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q7 _ 3 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ q21
                      have q23 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
                      have q25 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q14) (@Iff.refl _) (dual b)
                      have q29 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2)
                                                            fun h => Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3))
                        (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) 8 q14 23 rfl rfl
                      have q30 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2)
                                                            fun h => Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3))
                        (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) 1 q9 23 rfl rfl
                      have q32 := Tropic.checked q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2) fun h =>
                                                         Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3))
                        (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
                      have q36 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2)
                                                            fun h => Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3))
                        (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) 0 q10 23 rfl rfl
                      have q37 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2)
                                                            fun h => Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3))
                        (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) 10 (Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)) 23 rfl rfl
                      have q38 := Tropic.Op.eqSub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)
                      have q39 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2))) q38 (@Ray.pair_comm G κ C (room Ω pos) q2 q3)
                      have q41 := Tropic.Lin.ofGood q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2)
                                                            fun h => Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3))
                        (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) false q5 false (Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2))
                        (Tropic.Pack.spot (Nat.pow 23 10)) q37 q39
                      have q47 := fun (q1 : ¬Much (jGoal G) q5 1) => have q27 := (fun (q26 : ¬Tropic.Cmp q7 q8 q9 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27)
                        (Tropic.Step.cmp_z _ _ _ _ q11) :); have q34 := (fun (q24 : Tropic.Cmp q7 q13 q5 q14) => have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q8 q8 q9 _ q30 q5 _ (@Tropic.spot_intro q7 _ 2 q5 23 rfl rfl)
                        (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 _ q8 q13 q5 _ (@Tropic.spot_intro q7 _ 2 q5 23 rfl rfl) q14 _ q29 q24 q28
                        (@Tropic.Mag.twoMark q7 q8)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q25 (Tropic.Step.cmp_link _ _ _ _ q24 q28) _ q31 q32 :); (Tropic.Mag.finish _ _ q33 :) :);
                        have q35 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q29 q34) :); have q44 := (fun (q12 : ¬Tropic.Cmp q7 q13 q5 q10) =>
                        have q40 := (Tropic.Lin.ofSmall q7 ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2)
                                                                fun h => Ray.pair q3 q3))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h =>
                        Ray.pair q2 q3)) (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9 (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) false q5 false q10 (Tropic.Pack.spot
                        (Nat.pow 23 0)) q36 q12 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q40 (Tropic.Pack.spot (Nat.pow 23 10)) q41 :); (Tropic.Lin.finish q7
                        ({ base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q9) (Tropic.fork q7 2 (fun h => q5) (Tropic.fork q7 3 (fun h => Ray.pair q2 q2) fun h => Ray.pair q3 q3)))
                             (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Ray.pair q2 q2 + Ray.pair q3 q3) (Tropic.fork q7 6 (fun h => 2 * Ray.pair q2 q3) fun h => Ray.pair q2 q3)) (Tropic.fork q7 8 (fun h => q14) (Tropic.fork q7 9
                        (fun h => Ray.pair q3 q2) fun h => Tropic.Op.sub q7 (Ray.pair q2 q3) (Ray.pair q3 q2)))) }) false q5 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q7 _ 2 q5 23 rfl rfl) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                        (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 10))))
                        (Tropic.Lin.plus _ _ _ _ _ q35 _ q42) 0 (@Tropic.checked q7 _ _ 23 rfl rfl) q28 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q28 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q11 q45 _ (@Tropic.Mag.plus q7 _ q8 _ (@Tropic.Mag.weak q7 _ q8 q8 q9 _ q30 q5 _ (@Tropic.spot_intro q7 _ 2 q5 23 rfl rfl)
                        (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 _ q8 q13 q5 _ (@Tropic.spot_intro q7 _ 2 q5 23 rfl rfl) q10 _ q36
                        (Classical.byContradiction q44) q28 (@Tropic.Mag.twoMark q7 q8))) (@Tropic.checked q7 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :)
                      exact Classical.byContradiction q47)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
