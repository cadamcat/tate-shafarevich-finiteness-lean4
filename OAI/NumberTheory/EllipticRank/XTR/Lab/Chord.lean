-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Fold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

def chord (X Y : E.Ray) := (X.d2 Y).sqrt
theorem legal_chord : Legal (chord (E:=E)) := by unfold chord; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_sqrt J_1) (Plot.app (Plot.app (legal_d2 J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
  (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)

variable (X Y Z : E.Ray)

theorem chord_spec : 0 ≤ X.chord Y ∧ X.chord Y ^ 2 = X.d2 Y := by
  simpa [chord,max_eq_left (X.d2_nonneg Y)] using (X.d2 Y).sqrt_props

theorem chord_triangle : X.chord Z ≤ X.chord Y + Y.chord Z := by
  have h : X.pair Y + Y.pair Z - X.pair Z - Y.pair Y ≤ X.chord Y * Y.chord Z :=
    le_of_sq_le_sq (by rw [mul_pow,(X.chord_spec Y).2,(Y.chord_spec Z).2]
                       exact X.quad_cs Y Y Z)
      (by (set_option backward.isDefEq.respectTransparency false in
           have q2 := @Scale.instIsStrictOrderedRingR G
           have q3 := Tropic.Step.prod_sign ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }) (chord X Y) (chord Y Z) (chord X Y * chord Y Z) rfl false false (And.left (@chord_spec G κ C E X Y))
             (And.left (@chord_spec G κ C E Y Z))
           exact Classical.byContradiction (fun (q1 : ¬0 ≤ chord X Y * chord Y Z) => q1 q3)))
  apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Scale.instIsStrictOrderedRingR G
                              have q3 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                                ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => chord X Y)
                                     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => chord Y Z) fun h => chord X Y + chord Y Z) }) 0 (chord X Y) 7 rfl rfl
                              have q4 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                                ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => chord X Y)
                                     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => chord Y Z) fun h => chord X Y + chord Y Z) }) 1 (chord Y Z) 7 rfl rfl
                              have q5 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                                ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => chord X Y)
                                     (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => chord Y Z) fun h => chord X Y + chord Y Z) }) 2 (chord X Y + chord Y Z) 7 rfl rfl
                              have q6 := Tropic.Lin.radd _ _ _ _ q3 _ _ q4 _ _ q5 (@Eq.refl (Scale.R G) (chord X Y + chord Y Z))
                              have q7 := Tropic.Lin.ofZero _ _ true (chord X Y + chord Y Z) _ (Tropic.Lin.rzNeg _ _ _ q6)
                              have q8 := Tropic.Lin.ofGood _ _ true (chord X Y + chord Y Z) false _ _ q3 (And.left (@chord_spec G κ C E X Y))
                              have q9 := Tropic.Lin.ofGood _ _ true (chord X Y + chord Y Z) false _ _ q4 (And.left (@chord_spec G κ C E Y Z))
                              have q10 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) q8 (Tropic.Pack.spot (Nat.pow 7 1)) q9
                              have q12 := fun (q1 : ¬0 ≤ chord X Y + chord Y Z) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q7 _ q10) 0 (@Tropic.checked _ _ _ 7 rfl rfl) q1
                              exact Classical.byContradiction q12))
  rw [add_sq,(X.chord_spec Y).2,(Y.chord_spec Z).2,(X.chord_spec Z).2,
    d2_formula,d2_formula,d2_formula]
  unfold energy; linarith

theorem chord_zip : (X + Z).chord (Y + Z) ≤ X.chord Y := by
  have : (X + Z).d2 (Y + Z) ≤ X.d2 Y := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (X.val w + Z.val w) (Y.val w + Z.val w) ^ 2 ≤ Flag.d (X.val w) (Y.val w) ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        exact Stat.le (@stat_d2 G κ C E (X + Z) (Y + Z)) (@stat_d2 G κ C E X Y) (id q0))); intro w; gcongr
    · exact Flag.d_nonneg ..
    · simpa using (X w).d_add (Y w) (Z w) (Z w)
  exact le_of_sq_le_sq (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := chord (X + Z) (Y + Z) ^ 2
                            have q3 := @Scale.instIsStrictOrderedRingR G
                            let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                            let q5 := Tropic.Op.sub q4 q2 (chord X Y ^ 2)
                            have q6 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2
                                                                  (X + Z) (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z)
                              (Y + Z))) fun h => Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) 0 q5 17 rfl rfl
                            have q7 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2
                                                                  (X + Z) (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z)
                              (Y + Z))) fun h => Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) 1 (chord X Y ^ 2 :) 17 rfl rfl
                            have q8 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2
                                                                  (X + Z) (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z)
                              (Y + Z))) fun h => Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) 2 q2 17 rfl rfl
                            have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 q2 (chord X Y ^ 2 :))
                            have q10 := Tropic.Op.subRow q4 (d2 (X + Z) (Y + Z)) (d2 X Y)
                            have q11 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2
                                                                   (X + Z) (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z)
                              (Y + Z))) fun h => Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) 3 (Tropic.Op.sub q4 (d2 (X + Z) (Y + Z)) (d2 X Y)) 17 rfl rfl
                            have q12 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2
                                                                   (X + Z) (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z)
                              (Y + Z))) fun h => Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) 4 (d2 X Y) 17 rfl rfl
                            have q13 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2
                                                                   (X + Z) (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z)
                              (Y + Z))) fun h => Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) 5 (d2 (X + Z) (Y + Z)) 17 rfl rfl
                            have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q10)
                            have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 17 rfl rfl) _ _ q13 q2 _ q8 (@Tropic.Op.subRow q4 q2 _)) _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _
                              (@Tropic.spot_intro q4 _ 7 _ 17 rfl rfl) _ _ q12 _ _ q7 (@Tropic.Op.subRow q4 _ _)))
                            have q16 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                            have q17 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (d2 (X + Z) (Y + Z)) (d2 X Y))) (Tropic.Op.leSub q4 (d2 (X + Z) (Y + Z)) (d2 X Y)) this
                            have q18 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q11 q17)
                            have q19 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 _) (@And.right _ _ (@chord_spec G κ C E _ _)))
                            have q20 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2
                                                                   (X + Z) (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z)
                              (Y + Z))) fun h => Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) 6 (Tropic.Op.sub q4 q2 (d2 (X + Z) (Y + Z))) 17 rfl rfl
                            have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) (@And.right _ _ (@chord_spec G κ C E X Y)))
                            have q22 := Tropic.spot_intro q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2
                                                                   (X + Z) (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z)
                              (Y + Z))) fun h => Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) 7 (Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y) :) 17 rfl rfl
                            have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q20 q19) (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q22 q21)
                            have q27 := fun (q1 : (¬q2 ≤ chord X Y ^ 2 :)) => have q25 := (fun (q24 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) q24) :);
                              (Tropic.Lin.finish q4 (({ base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => chord X Y ^ 2) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (d2 (X + Z)
                                                          (Y + Z)) (d2 X Y))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => d2 X Y) fun h => d2 (X + Z) (Y + Z)) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q2 (d2 (X + Z) (Y + Z))) fun h =>
                                 Tropic.Op.sub q4 (chord X Y ^ 2) (d2 X Y))) } : (Tropic.Basis q4)) :) true q5 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))
                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q23) 0 (@Tropic.checked q4 _ _ 17 rfl rfl) q25 :)
                            exact Classical.byContradiction q27)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := fun (q1 : ¬0 ≤ chord X Y) => q1 (And.left (@chord_spec G κ C E X Y))
                                                                       exact Classical.byContradiction q2))

/-- Matching steps give matching paths by nonexpansion;
no system of beams needed. -/
theorem near_end {p : G.R} {n : ℕˢ} [G.Small (HFin n)]
    {f g : ℕˢ → E.Ray}
    (card : G.res (hcard (HFin n)) ≼ₐ[p] 1)
    (lf : Legal f) (lg : Legal g)
    (start : f 0 ≈ᵣ[p] g 0)
    (step : ∀ i : HFin n, ∃ A,
       f (hval i+1) ≈ᵣ[p] f (hval i) + A ∧ g (hval i+1) ≈ᵣ[p] g (hval i) + A) :
    f n ≈ᵣ[p] g n := by
  have : (f n).chord (g n) - (f 0).chord (g 0) ≤ₐ[p] 0 := by
    rw [← Legal.sum_step (f:=fun i => (f i).chord (g i)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_chord J) (Plot.app (lf J) ‹Plot x›)) (Plot.app (lg J) ‹Plot x›))]
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), AlmostLE p (chord (f (hval i + 1)) (g (hval i + 1)) - chord (f (hval i)) (g (hval i))) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q10 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q21 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q6 := (fun (q4 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q4)) 1 :); have q7 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @hval._proof_1 n (q2 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty n) q1 :); have q12 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q11 q3 :); have q13 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q7
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q1 :); have q15 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q13 q14) :);
          have q16 := (Plot.app (@legal_chord G κ C E q1) (Plot.app (lf q1) q15) :); have q17 := (Plot.app (@Scale.legal_sub G q1) (Plot.app q16 (Plot.app (lg q1) q15)) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ (lg q1) (fun i => hval
          (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ (lf q1) (fun i => hval (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q20 := (Plot.app (Plot.app
          (@legal_chord G κ C E q1) q19) q18 :); (Plot.app q17 q20 :)
        have q22 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => chord (f
          (hval i + 1)) (g (hval i + 1)) - chord (f (hval i)) (g (hval i))) q21
        have q23 := @Scale.small_hFinite _ _ qi1
        have q24 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
        have q25 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q24
        have q26 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
        have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => chord (f (hval i + 1)) (g (hval i + 1)) - chord (f (hval i)) (g
          (hval i))) q22
        have q28 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n))))
        have q29 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
        have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ q29
        have q31 := @Scale.instIsStrictOrderedRingR G
        have q32 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q23 q26
        have q33 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q23 (@Scale.Small.testable _ _ qi1) q26
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay Scale.sum false p) _ _ _ _ q27 q28 card q0))
    intro i
    obtain ⟨A,x,y⟩ := step i
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := f (hval i + 1)
     let q3 := g (hval i + 1)
     let q4 := chord q2 q3 - chord (f (hval i)) (g (hval i))
     have q6 := @Scale.instIsStrictOrderedRingR G
     let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := chord (g (hval i) + A) q3
     let q10 := q9 ^ 2
     have q11 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q10 _) (@And.right _ _ (@chord_spec G κ C E _ q3)))
     let q12 := q4 - 0
     let q13 := max q12 0
     let q14 := Tropic.Op.sub q7 q13 (Tropic.Step.zero q7)
     let q15 := chord q2 (f (hval i) + A)
     let q16 := q15 ^ 2
     let q17 : (Tropic.Basis q7) := { base := 37, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => d2 (g (hval i) + A) q3) (Tropic.fork q7 1 (fun h => Tropic.Step.one q7) fun h => q13))
                                        (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q10) fun h => q14))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q10 (d2 (g (hval i) + A) q3)) (Tropic.fork q7 7
                                        (fun h => q4) fun h => chord (f (hval i)) (g (hval i)))) (Tropic.fork q7 9 (fun h => chord q2 q3) (Tropic.fork q7 10 (fun h => q12) fun h => Tropic.Step.zero q7)))) (Tropic.fork q7 17
       (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 q13 q12) (Tropic.fork q7 13 (fun h => q15) fun h => chord (f (hval i) + A) q3)) (Tropic.fork q7 15 (fun h => q15 + chord (f (hval i) + A) q3) (Tropic.fork q7 16
       (fun h => Tropic.Op.sub q7 (chord q2 q3) (q15 + chord (f (hval i) + A) q3)) fun h => chord (f (hval i) + A) (g (hval i) + A)))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => chord (f (hval i) + A) (g (hval i) + A) + q9)
       (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 (chord (f (hval i) + A) q3) (chord (f (hval i) + A) (g (hval i) + A) + q9)) fun h => Tropic.Op.sub q7 (chord (f (hval i) + A) (g (hval i) + A)) (chord (f (hval i)) (g (hval i)))))
       (Tropic.fork q7 21 (fun h => Tropic.Op.sub q7 q16 (d2 q2 (f (hval i) + A))) (Tropic.fork q7 22 (fun h => d2 q2 (f (hval i) + A)) fun h => q16)))) }
     have q18 := Tropic.spot_intro q7 q17 6 (Tropic.Op.sub q7 q10 (d2 (g (hval i) + A) q3)) 37 rfl rfl
     have q20 := Tropic.Lin.ofGood q7 q17 true q10 true (Tropic.Op.sub q7 q10 (d2 (g (hval i) + A) q3)) (Tropic.Pack.spot (Nat.pow 37 6)) q18 q11
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q4 _ (@Tropic.spot_intro q7 q17 7 q4 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 8 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 9 _ 37 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q12 _ (@Tropic.spot_intro q7 q17 10 q12 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 11 _ 37 rfl rfl) q4 _ (@Tropic.spot_intro q7 q17 7 q4 37 rfl rfl)
       (@Tropic.Op.subRow q7 q4 _)))
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 12 _ 37 rfl rfl) q12 _ (@Tropic.spot_intro q7 q17 10 q12 37 rfl rfl) q13 _ (@Tropic.spot_intro q7 q17 2 q13 37 rfl rfl)
       (@Tropic.Op.subRow q7 q13 q12)) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q14 _ (Tropic.spot_intro q7 q17 5 q14 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 11 _ 37 rfl rfl) q13 _
       (@Tropic.spot_intro q7 q17 2 q13 37 rfl rfl) (@Tropic.Op.subRow q7 q13 _)))
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 17 _ 37 rfl rfl) q9 _ (@Tropic.spot_intro q7 q17 3 q9 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 18 _ 37 rfl rfl) rfl) _
       (@Tropic.Lin.rzPlus q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 19 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 18 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 14 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
       (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 20 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 8 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 17 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q17 _ (@Tropic.Lin.radd q7 q17 q15 _ (@Tropic.spot_intro q7 q17 13 q15 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 14 _ 37 rfl rfl) _ _
       (@Tropic.spot_intro q7 q17 15 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 16 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 9 _ 37 rfl rfl)
       (@Tropic.Op.subRow q7 _ _))) _ q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26) _ q28
     have q30 := Tropic.spot_intro q7 q17 11 (Tropic.Step.zero q7) 37 rfl rfl
     have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q7))
     have q32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q30 q31) 2
     have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q29) _ q32
     have q36 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q14 _ (Tropic.spot_intro q7 q17 5 q14 37 rfl rfl) _ _ q30 q13 _ (Tropic.spot_intro q7 q17 2 q13 37 rfl rfl)
       (@Tropic.Op.subRow q7 q13 _)))
     have q37 := Tropic.Lin.ofGood _ _ false q13 false _ _ q30 rfl
     have q51 := Tropic.spot_intro q7 q17 1 (Tropic.Step.one q7) 37 rfl rfl
     have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q16 _) (@And.right _ _ (@chord_spec G κ C E q2 _)))
     have q54 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q7 q17 21 _ 37 rfl rfl) q53
     have q68 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.ofOne _ _ _ q51)
     have q80 := Tropic.spot_intro q7 q17 16 (Tropic.Op.sub q7 (chord q2 q3) (q15 + chord (f (hval i) + A) q3)) 37 rfl rfl
     have q81 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (chord q2 q3) (q15 + chord (f (hval i) + A) q3))) (@Tropic.Op.leSub q7 _ _) (@chord_triangle G κ C E q2 (f (hval i) + A) q3)
     have q83 := Tropic.spot_intro q7 q17 19 (Tropic.Op.sub q7 (chord (f (hval i) + A) q3) (chord (f (hval i) + A) (g (hval i) + A) + q9)) 37 rfl rfl
     have q84 := @chord_triangle G κ C E (f (hval i) + A) (g (hval i) + A) q3
     have q85 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (chord (f (hval i) + A) q3) (chord (f (hval i) + A) (g (hval i) + A) + q9))) (@Tropic.Op.leSub q7 _ _) q84
     have q86 := Tropic.spot_intro q7 q17 20 (Tropic.Op.sub q7 (chord (f (hval i) + A) (g (hval i) + A)) (chord (f (hval i)) (g (hval i)))) 37 rfl rfl
     have q87 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (chord (f (hval i) + A) (g (hval i) + A)) (chord (f (hval i)) (g (hval i))))) (@Tropic.Op.leSub q7 _ _) (@chord_zip G κ C E (f (hval i)) (g (hval i)) A)
     have q88 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q83 q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q86 q87)
     have q109 := Tropic.spot_intro q7 q17 0 (d2 (g (hval i) + A) q3) 37 rfl rfl
     have q110 := @Iff.mp _ (¬Tropic.Cmp q7 p (Tropic.Step.one q7) (d2 (g (hval i) + A) q3)) (@Iff.refl _) (Near.symm y)
     have q111 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 37 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) 2)
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 4)))))))) 37 rfl rfl
     have q113 := fun (q1 : ¬AlmostLE p q4 0) => have q41 := (fun (q40 : ¬Tropic.Cmp q7 p (Tropic.Step.one q7) q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41)
       (@Tropic.Step.cmp_z q7 p _ _ (@Iff.mp _ _ (@Iff.refl _) (@Near.symm G κ C E q3 _ p y))) :); have q44 := (fun (q35 : ¬Tropic.Cmp q7 q8 q13 q14) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q17 5 q14 37 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 11)) q37 (Tropic.Pack.spot (Nat.pow 37 5)) q38 :); (Tropic.Lin.finish q7 q17 false q13 false (Tropic.Pack.spot
       (Nat.pow 37 2)) (Tropic.spot_intro q7 q17 2 q13 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 5)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q7 q17 _ 37 rfl rfl) q42 :) :); have q47 := (fun
       (q34 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q13 q12)) => have q45 := (Tropic.Op.maxComp q7 q12 (Tropic.Step.zero q7) q34 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 q45 :) :);
       have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q7 q17 12 _ 37 rfl rfl) q48 :); have q59 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q44) q42 :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q7 q17 2 q13 37 rfl rfl) (Classical.byContradiction q41) (@Tropic.Step.cmp_z q7 p _ _ (@Iff.mp _ _ (@Iff.refl _)
       (@Near.symm G κ C E q3 _ p y))) (Tropic.Mag.rootMark q7 p) :); have q76 := (fun (q50 : Tropic.Cmp q7 q8 q14 q15) => have q61 := (fun (q58 : Tropic.Good q7 true true q16) => Tropic.Step.cmp_link _ _ _ _ q50 q59 (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q7 q15 q16 1 rfl) (@Tropic.Step.sign_zero q7 q16 (@Tropic.Step.pow_even q7 q15 q16 1 rfl) q58)) :); have q63 := (fun (q52 : ¬Tropic.Cmp q7 q8 q16 (d2 q2 (f (hval i) + A))) =>
       have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q17 22 _ 37 rfl rfl) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 22))) q55 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 21))) q54 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q17 _ q16 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 21 _ 37 rfl rfl) _ _
       (@Tropic.spot_intro q7 q17 22 _ 37 rfl rfl) q16 _ (Tropic.spot_intro q7 q17 23 q16 37 rfl rfl) (@Tropic.Op.subRow q7 q16 _))) _ q56 :); (Tropic.Lin.finish q7 q17 true q16 true (Tropic.Pack.spot (Nat.pow 37 23))
       (Tropic.spot_intro q7 q17 23 q16 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 21))))) q57 0 (@Tropic.checked q7 q17 _ 37 rfl rfl) q61 :) :); have q66 := (fun
       (q64 : Tropic.Good q7 false false q16) => Tropic.Step.cmp_link _ _ _ _ q50 q59 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q15 q16 1 rfl) q64) :); have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q66 :);
       have q70 := (Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.negUnit q7 q17 _ (@Tropic.Mag.ofPow q7 q17 q15 _ (Tropic.spot_intro q7 q17 13 q15 37 rfl rfl) q16 _ (Tropic.spot_intro q7 q17 23 q16 37 rfl rfl) 2 rfl
       (@Tropic.Step.cmp_link q7 q8 q14 q15 q50 q59))) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q69 2) _ q70 :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q17 p _
       (@Tropic.Mag.weak q7 q17 p q8 q14 _ (Tropic.spot_intro q7 q17 5 q14 37 rfl rfl) q15 _ (Tropic.spot_intro q7 q17 13 q15 37 rfl rfl) q50 q59 (@Tropic.Mag.twoMark q7 p)) 2) _ (@Tropic.Mag.weak q7 q17 p q8 q16 _
       (Tropic.spot_intro q7 q17 23 q16 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 22 _ 37 rfl rfl) (Classical.byContradiction q63) q66 (@Tropic.Mag.twoMark q7 p)) :); have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q17 p _
       (@Tropic.Mag.weak q7 q17 p q8 q13 _ (Tropic.spot_intro q7 q17 2 q13 37 rfl rfl) q14 _ (Tropic.spot_intro q7 q17 5 q14 37 rfl rfl) (Classical.byContradiction q44) q42 (@Tropic.Mag.twoMark q7 p)) 2) _ q72 :);
       have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q71) _ q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q17 22 _ 37 rfl rfl) _ _ q51 (@Iff.mp _ _ (@Iff.refl _) x) q67 _ q74
       (@Tropic.checked q7 q17 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q17 13 q15 37 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) q77 :); have q93 := (fun (q90 : Tropic.Good q7 true true q14) => have q91 := (Tropic.Step.sign_zero _ q14
       (Tropic.Op.maxY q7 q12 (Tropic.Step.zero q7)) q90 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q42 q91 :) :); have q95 := (fun (q24 : ¬Tropic.Cmp q7 q8 q14 q9) =>
       have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q17 3 q9 37 rfl rfl) q24 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q80 q81) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) q79 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q78) _ (Tropic.Lin.plus _ _ _ _ _ q82 _ q88) :);
       (Tropic.Lin.finish q7 q17 true q14 true (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.spot_intro q7 q17 5 q14 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot
       (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 18)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))))))))
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 11)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 20)))))) q89 0 (@Tropic.checked q7 q17 _ 37 rfl rfl) q93 :) :); have q97 := (fun (q23 : Tropic.Good q7 true true q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q59 (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q7 q9 q10 1 rfl) (@Tropic.Step.sign_zero q7 q10 (@Tropic.Step.pow_even q7 q9 q10 1 rfl) q23)) :); have q99 := (fun (q5 : ¬Tropic.Cmp q7 q8 q10 (d2 (g (hval i) + A) q3)) =>
       have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q17 0 _ 37 rfl rfl) q5 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q19 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 6))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q10 _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 6 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 0 _ 37 rfl rfl) q10 _
       (@Tropic.spot_intro q7 _ 4 q10 37 rfl rfl) (@Tropic.Op.subRow q7 q10 _))) _ q21 :); (Tropic.Lin.finish q7 q17 true q10 true (Tropic.Pack.spot (Nat.pow 37 4)) (@Tropic.spot_intro q7 _ 4 q10 37 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) q22 0 (@Tropic.checked q7 q17 _ 37 rfl rfl) q97 :) :); have q102 := (fun (q100 : Tropic.Good q7 false false q10) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q95) q59 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q9 q10 1 rfl) q100) :); have q103 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q102 :); have q104 := (Tropic.Mag.ofUnit _ _ p _
       (@Tropic.Mag.negUnit q7 q17 _ (@Tropic.Mag.ofPow q7 q17 q9 _ (Tropic.spot_intro q7 q17 3 q9 37 rfl rfl) q10 _ (@Tropic.spot_intro q7 q17 4 q10 37 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q7 q8 q14 q9
       (Classical.byContradiction q95) q59))) :); have q105 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q69 2) _ q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q17 p _ (@Tropic.Mag.weak q7 q17 p q8 q14 _
       (Tropic.spot_intro q7 q17 5 q14 37 rfl rfl) q9 _ (Tropic.spot_intro q7 q17 3 q9 37 rfl rfl) (Classical.byContradiction q95) q59 (@Tropic.Mag.twoMark q7 p)) 2) _ (@Tropic.Mag.weak q7 q17 p q8 q10 _
       (@Tropic.spot_intro q7 q17 4 q10 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 0 _ 37 rfl rfl) (Classical.byContradiction q99) q102 (@Tropic.Mag.twoMark q7 p)) :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q17 p _
       (@Tropic.Mag.weak q7 q17 p q8 q13 _ (Tropic.spot_intro q7 q17 2 q13 37 rfl rfl) q14 _ (Tropic.spot_intro q7 q17 5 q14 37 rfl rfl) (Classical.byContradiction q44) q42 (@Tropic.Mag.twoMark q7 p)) 2) _ q106 :);
       have q108 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q105) _ q107 :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ q109 _ _ q51 q110 q103 _ q108 q111 :); (Tropic.Mag.finish _ _ q112 :)
     exact Classical.byContradiction q113)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := chord (f n) (g n)
   let q6 := chord (f 0) (g 0)
   let q7 := d2 (f n) (g n)
   let q8 := q5 ^ 2
   let q9 := q6 ^ 2
   let q10 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => max (q5 - q6 - 0) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                      (fun h => q5) fun h => q8) (Tropic.fork q4 5 (fun h => q5 - q6) fun h => q6))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => q5 - q6 - 0) (Tropic.fork q4 8 (fun h => Tropic.Step.zero q4) fun h =>
     Tropic.Op.sub q4 (max (q5 - q6 - 0) 0) (q5 - q6 - 0))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 q8 q7) fun h => Tropic.Op.sub q4 q9 (d2 (f 0) (g 0))) (Tropic.fork q4 12 (fun h => d2 (f 0) (g 0)) fun h => q9))) }
   have q11 := Tropic.spot_intro q4 q10 7 (q5 - q6 - 0) 19 rfl rfl
   have q12 := Tropic.spot_intro q4 q10 8 (Tropic.Step.zero q4) 19 rfl rfl
   have q13 := Tropic.Op.subRow q4 (q5 - q6) (Tropic.Step.zero q4)
   have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q4 q10 5 (q5 - q6) 19 rfl rfl) q13
   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 9 _ 19 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q4 q10 0 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _))
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 19 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 6 q6 19 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 3 q5 19 rfl rfl) (@Tropic.Op.subRow q4 q5 q6)) _
     (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
   have q17 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q4))
   have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q12 q17)
   let q20 := Tropic.Step.two q4
   have q21 := Tropic.spot_intro q4 q10 12 (d2 (f 0) (g 0)) 19 rfl rfl
   have q22 := Tropic.spot_intro q4 q10 1 (Tropic.Step.one q4) 19 rfl rfl
   have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q9 _) (@And.right _ _ (@chord_spec G κ C E _ _)))
   have q25 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q4 q10 11 _ 19 rfl rfl) q24
   have q31 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q4 q10 _ (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 10 _ 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q10 2 q7 19 rfl rfl) q8 _
     (@Tropic.spot_intro q4 q10 4 q8 19 rfl rfl) (@Tropic.Op.subRow q4 q8 q7)))
   have q33 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q8 q7) (@And.right _ _ (@chord_spec G κ C E _ _)))
   have q34 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q10 10 _ 19 rfl rfl) q33
   have q66 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q4 q10 9 _ 19 rfl rfl) (@Tropic.Op.maxX q4 _ _)
   have q77 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q22)
   have q79 := Tropic.Mag.ofUnit _ _ p _ q77
   have q83 := Tropic.spot_intro q4 q10 0 (max (q5 - q6 - 0) 0) 19 rfl rfl
   have q84 := @Iff.mp _ (¬Tropic.Cmp q4 p (Tropic.Step.one q4) (max (q5 - q6 - 0) 0)) (@Iff.refl _) this
   have q85 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2))))) 19 rfl rfl
   have q87 := fun (q1 : ¬Near p (f n) (g n)) => have q38 := (fun (q37 : ¬Tropic.Cmp q4 p (Tropic.Step.one q4) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q41 := (fun (q36 : Tropic.Good q4 true true q7) =>
     have q39 := (Tropic.Step.sign_zero q4 q7 (@d2_nonneg G κ C E (f n) (g n)) q36 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (@Tropic.Step.cmp_z q4 p _ _ (@Iff.mp _ _ (@Iff.refl _) this)) q39 :) :); have q43 := (fun
     (q30 : ¬Tropic.Cmp q4 q20 q7 q8) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 4 q8 19 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q32
     (Tropic.Pack.spot (Nat.pow 19 10)) q34 :); (Tropic.Lin.finish q4 q10 true q7 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q4 q10 2 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 10))))
     (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q4 q10 _ 19 rfl rfl) q41 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (@Tropic.Step.cmp_z q4 p _ _ (@Iff.mp _ _ (@Iff.refl _) this)) :);
     have q46 := (fun (q29 : Tropic.Good q4 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q44 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q5 q8 1 rfl) q29) :);
     have q55 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q10 2 q7 19 rfl rfl) (Classical.byContradiction q38) (@Tropic.Step.cmp_z q4 p _ _ (@Iff.mp _ _ (@Iff.refl _) this)) (Tropic.Mag.rootMark q4 p) :);
     have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q8 19 rfl rfl) (Classical.byContradiction q43) q44 (Tropic.Mag.twoMark q4 p) :); have q63 := (fun
     (q19 : Tropic.Cmp q4 q20 q5 q6) => have q48 := (fun (q28 : Tropic.Good q4 true true q9) => Tropic.Step.cmp_link _ _ _ _ q19 q46 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q6 q9 1 rfl) (@Tropic.Step.sign_zero q4 q9
     (@Tropic.Step.pow_even q4 q6 q9 1 rfl) q28)) :); have q50 := (fun (q23 : ¬Tropic.Cmp q4 q20 q9 (d2 (f 0) (g 0))) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q10 _ q9 _ (@Tropic.Lin.radd q4 q10 _ _
     (@Tropic.spot_intro q4 q10 11 _ 19 rfl rfl) _ _ q21 q9 _ (Tropic.spot_intro q4 q10 13 q9 19 rfl rfl) (@Tropic.Op.subRow q4 q9 _))) _ q26 :); (Tropic.Lin.finish q4 q10 true q9 true (Tropic.Pack.spot (Nat.pow 19 13))
     (Tropic.spot_intro q4 q10 13 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) q27 0 (@Tropic.checked q4 q10 _ 19 rfl rfl) q48 :) :); have q53 := (fun
     (q51 : Tropic.Good q4 false false q9) => Tropic.Step.cmp_link _ _ _ _ q19 q46 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q6 q9 1 rfl) q51) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q53 :);
     have q56 := (Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.negUnit q4 q10 _ (@Tropic.Mag.ofPow q4 q10 q6 _ (Tropic.spot_intro q4 q10 6 q6 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q10 13 q9 19 rfl rfl) 2 rfl
     (@Tropic.Step.cmp_link q4 q20 q5 q6 q19 q46))) :); have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q10 p _ (@Tropic.Mag.ofPow q4 q10 q5 _ (@Tropic.spot_intro q4 q10 3 q5 19 rfl rfl) q8 _
     (Tropic.spot_intro q4 q10 4 q8 19 rfl rfl) 2 rfl q46)) _ q56 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 13 q9 19 rfl rfl) _ _ q21 (Classical.byContradiction q50) q53 (Tropic.Mag.twoMark q4 p) :);
     have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q10 p _ (@Tropic.Mag.weak q4 q10 p q20 q5 _ (@Tropic.spot_intro q4 q10 3 q5 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 6 q6 19 rfl rfl) q19 q46
     (Tropic.Mag.twoMark q4 p)) 2) _ q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q57) _ (Tropic.Mag.plus _ _ _ _ q58 _ q60) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q22 (@Iff.mp _ _
     (@Iff.refl _) start) q54 _ q61 (@Tropic.checked q4 q10 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 6 q6 19 rfl rfl) q63 :); have q73 := (fun
     (q69 : Tropic.Good q4 true true q5) => have q70 := (Tropic.Step.sign_zero q4 q5 (@And.left _ _ (@chord_spec G κ C E _ _)) q69 :); have q71 := (@Iff.mpr (Tropic.Good q4 false false q8) (Tropic.Good q4 false false q5)
     (Tropic.Step.pow_zero_link q4 q5 q8 1 rfl) q70 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q44 q71 :) :); have q75 := (fun (q2 : ¬Tropic.Promo q4 true q5 (max (q5 - q6 - 0) 0)) =>
     have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q10 0 _ 19 rfl rfl) q2 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q65 (Tropic.Pack.spot (Nat.pow 19 9)) q66 :);
     have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q64 _ q67 :); (Tropic.Lin.finish q4 q10 true q5 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q4 _ 3 q5 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q68) 0 (@Tropic.checked q4 q10 _ 19 rfl rfl) q73 :) :);
     have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :); have q78 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.strong q4 q10 p p _ _ (@Tropic.spot_intro q4 q10 0 _ 19 rfl rfl) _ _ q22 (@Iff.mp _ _
     (@Iff.refl _) this) (Tropic.Step.cmp_link _ q20 _ _ q76 q46)) :); have q80 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.times q4 q10 p _ (@Tropic.Mag.weak q4 q10 p q20 q5 _ (@Tropic.spot_intro q4 q10 3 q5 19 rfl rfl) _ _
     (@Tropic.spot_intro q4 q10 0 _ 19 rfl rfl) q76 q46 (Tropic.Mag.twoMark q4 p)) 2) :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q10 p _ (@Tropic.Mag.ofPow q4 q10 q5 _ (@Tropic.spot_intro q4 q10 3 q5 19 rfl rfl) q8 _
     (Tropic.spot_intro q4 q10 4 q8 19 rfl rfl) 2 rfl q46)) _ q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q78) _ q81 :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ q83 _ _ q22 q84
     (Tropic.Step.cmp_link _ q20 _ _ q76 q46) _ q82 q85 :); (Tropic.Mag.finish _ _ q86 :)
   exact Classical.byContradiction q87)

end OAI.NumberTheory.RankCircuits.XTR.Lab.Ray
