-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open Gain Tally

omit [Deep G] in
theorem slide (g : HPerm Ω) (X Y : (room Ω pos).Ray) :
    (X.pull g).pair Y = X.pair (Y.pull g⁻¹) := by
  rw [← Ray.pull_pair g X,← Ray.pull_mul,inv_mul_cancel,Ray.pull_self]

omit [Deep G] in
theorem pull_mild {p : G.R} {X : (room Ω pos).Ray} (h : X.Mild p) (g : HPerm Ω) :
    (X.pull g).Mild p := by rwa [Ray.Mild,Ray.pull_energy]

variable {g : HPerm Ω}

theorem bank_perm (p : HPerm Bank) (f : Bank → G.R) (l : Legal f) :
    Scale.sum (fun i => f (p i)) = Scale.sum f := by
  have := ravg_reindex p (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Bank Bank) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bank) Bank) p) J) ‹Plot x›)) (HEquiv.equiv p).bijective l
  rw [Deck.bank_avg _ (by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Bank Bank) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bank) Bank) p) J) ‹Plot x›))),Deck.bank_avg _ l] at this
  exact mul_left_cancel₀ (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              let q2 := pool.val
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Tropic.Step.one q5
                              have q7 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                              let q8 := Q 506000000
                              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
                              have q10 := Tropic.Step.cmp_link q5 (Scale.v polish) (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                              let q11 := Scale.R.val (Scale.res G q2)
                              let q12 := q2 - q11
                              let q13 : (Hy ℝ) := hnatCast N
                              let q14 := q13⁻¹
                              let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q12) (Tropic.fork q5 1 (fun h => q6) fun h => q13)) (Tropic.fork q5 3 (fun h => q14)
                                                                 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q8) fun h => q8))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => Q 509000000) fun h =>
                                Tropic.Step.cost q5 (Q 509000000))) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q13 q8) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 q2 q14) fun h => q11))) }
                              have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl)
                              have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q16) 2
                              let q19 := Tropic.Step.two q5
                              have q20 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 10 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q5 q15 5 q8 15 rfl rfl) q13 _
                                (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) (@Tropic.Op.subRow q5 q13 q8)))
                              have q22 := Tropic.spot_intro q5 q15 10 (Tropic.Op.sub q5 q13 q8) 15 rfl rfl
                              have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 q8) (@QN_cast _))
                              have q26 := fun (q18 : ¬Tropic.Cmp q5 q19 q8 q13) => have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) q18 :); have q24 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q21 (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q22 q23) :);
                                (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q15 5 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot
                                   (Nat.pow 15 10)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q8) (@And.left _ _ (@Q_large _))) :)
                              have q29 := fun (q27 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                (Tropic.Step.of_zero q5 q8 true q27)
                              have q30 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29
                              have q31 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q14 15 rfl rfl) rfl q30
                              have q32 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q31)
                              have q33 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q8 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                              have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) (Classical.byContradiction q26) q29 (Tropic.Mag.twoMark q5 (Scale.v G))
                              have q37 := Tropic.spot_intro q5 q15 11 (Tropic.Op.sub q5 q2 q14) 15 rfl rfl
                              have q38 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) pool_val)
                              have q43 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ q37 q14 _ (Tropic.spot_intro q5 q15 3 q14 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl)
                                (@Tropic.Op.subRow q5 q2 q14)))
                              have q45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) pool_val)
                              have q48 := Iff.mpr (Tropic.Step.inv_good q5 q13 q14 rfl true false) (trop_hnatCast (QN 506000000))
                              have q51 := fun (q47 : Tropic.Good q5 true true q14) => have q49 := (Iff.mp (Tropic.Step.inv_good q5 q13 q14 rfl false false) (Tropic.Step.sign_zero _ _ q48 q47) :);
                                (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 q49 :)
                              have q53 := fun (q42 : ¬Tropic.Cmp q5 q19 q14 q2) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl) q42 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 15 6))) q44 (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q37 q45) :);
                                (Tropic.Lin.finish q5 q15 true q14 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q15 3 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot
                                   (Nat.pow 15 11)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q51 :)
                              have q56 := fun (q54 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 (@Iff.mp _ _ (Tropic.Step.inv_good q5 q13 q14 rfl false false) q54)
                              have q59 := fun (q41 : Tropic.Good q5 true true q2) => have q57 := (Tropic.Step.sign_zero q5 q2 (And.left (cost pool)) q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q56 q57 :)
                              have q61 := fun (q35 : ¬Tropic.Cmp q5 q19 q2 q14) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 3 q14 15 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q37 q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ _
                                (@Tropic.Lin.ofZero q5 q15 _ q2 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 11 _ 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q15 3 q14 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl)
                                (@Tropic.Op.subRow q5 q2 q14))) _ q39 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) q40 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q59 :)
                              have q62 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q56
                              have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q14 15 rfl rfl) (Classical.byContradiction q61) q62 (Tropic.Mag.twoMark q5 (Scale.v G))
                              have q64 := Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q63)
                              have q65 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q32) _ q64
                              have q67 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 q2 15 rfl rfl) q3 q10 _ q65
                                (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :)
                              have q68 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q67)
                              have q69 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q68
                              have q81 := Tropic.spot_intro q5 q15 4 (Tropic.Step.cost q5 q8) 15 rfl rfl
                              have q82 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) q8) (Q 509000000))
                              have q83 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q82)
                              have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q31) _ (Tropic.Mag.marked _ _ _ _ _ q81 q83)
                              have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.negUnit q5 q15 _ q16)) _ q84
                              have q88 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 q8) (@QN_cast _))
                              have q95 := fun (q91 : Tropic.Good q5 true true q13) => have q92 := (Iff.mpr (Tropic.Step.inv_good q5 q13 q14 rfl true true) q91 :); have q93 := (Iff.mp (Tropic.Step.inv_good q5 q13 q14 rfl false false)
                                (Tropic.Step.sign_zero _ _ q48 q92) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 q93 :)
                              have q97 := fun (q86 : ¬Tropic.Cmp q5 q19 q13 q8) => have q87 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 5 q8 15 rfl rfl) q86 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 15 5))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q22 q88) :); have q90 := (Tropic.Lin.plus _ _ _ _ _
                                (@Tropic.Lin.ofZero q5 q15 _ q13 _ (@Tropic.Lin.radd q5 q15 _ _ q22 q8 _ (Tropic.spot_intro q5 q15 5 q8 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) (@Tropic.Op.subRow q5 q13 q8))) _ q89 :);
                                (Tropic.Lin.finish q5 q15 true q13 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10))
                                   (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 15 10))))) q90 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q95 :)
                              have q98 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) q8) (Q 509000000))
                              have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q8 15 rfl rfl) (Classical.byContradiction q97) q30 q98
                              have q102 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
                              have q104 := Tropic.spot_intro q5 q15 7 (Q 509000000) 15 rfl rfl
                              have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q16) _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.marked q5 q15 _ _ _ (@Tropic.spot_intro q5 q15 8 _ 15 rfl rfl)
                                (@Tropic.Mag.rightMark q5 _ _ _ q82)) _ (@Tropic.Mag.weak q5 q15 _ q19 _ _ q104 _ _ (@Tropic.spot_intro q5 q15 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q9) q98))
                              have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ q104 q9 q10 _ q105 (@Tropic.checked q5 q15 _ 15 rfl rfl)
                              have q107 := Tropic.spot_intro q5 q15 9 (Q 510000000) 15 rfl rfl
                              have q108 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                              have q109 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q108)
                              have q110 := Tropic.Mag.weak _ _ _ _ _ _ q107 _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q109) (@Tropic.Mag.leftMark q5 _ _ q8 (Tropic.Mag.leftMark _ _ _ _ q82))
                              have q111 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) 15 rfl rfl
                              have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ q107 q109 q10 _ q110 q111
                              have q114 := fun (q1 : ¬cash pool G ≠ 0) => have q72 := (fun (q71 : ¬cash pool G = 0) => q1 (Iff.mpr (Iff.refl (¬cash pool G = 0)) q71) :); have q73 := (@Iff.mp _ (Tropic.Good q5 false false q11) (@RTrop.eq G
                                (cash pool G) 0) (Classical.byContradiction q72) :); have q74 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q15 12 q11 15 rfl rfl) (Tropic.Step.of_zero q5 q11 true q73) :); have q79 := (fun
                                (q70 : ¬Tropic.Promo q5 true q2 q12) => have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) q70 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 15 12))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q2 _ (@Tropic.Lin.radd q5 q15 q12 _
                                (@Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) q11 _ (@Tropic.spot_intro q5 q15 12 q11 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q11))) _ q76 :);
                                (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 15 0))))) q77 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q59 :) :); have q80 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79) :); have q100 := (Tropic.Mag.plus _ _ _ _
                                (@Tropic.Mag.weak q5 q15 _ q19 q2 _ (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) q80 q62 (@Tropic.Mag.twoMark q5 _)) _ q99 :);
                                have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q19 q8 _ (Tropic.spot_intro q5 q15 5 q8 15 rfl rfl) _ _ q81 (@Tropic.Step.cost_lb q5 q8) q29
                                (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q19 q14 _ (Tropic.spot_intro q5 q15 3 q14 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 6 q2 15 rfl rfl) (Classical.byContradiction q53) q56
                                (@Tropic.Mag.twoMark q5 _))) _ q100 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) q69
                                (Tropic.Step.cmp_link _ q19 _ _ q80 q62) _ (Tropic.Mag.plus _ _ _ _ q85 _ q101) q102 :); have q113 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q106) q112 :); (Tropic.Mag.finish _ _ q113 :)
                              exact Classical.byContradiction q114)) this

/-- Matching under a sample permutation: sums match if atoms match up
to permutation. As in `Fold`, test against both sums (cross lower bound,
self additive), using pullback identity for pairings. -/
theorem spin_score {F : Bay (room Ω pos) (peak G)}
    {X Y} {a b : Bank → (room Ω pos).Ray}
    (x : F.Score a X) (y : F.Score b Y) (p : HPerm Bank)
    (h : ∀ i, (a (p i)).pull g ≈ᵣ[peak G] b i) :
    X.pull g ≈ᵣ[peak G] Y := by
  have la : Legal a := x.legal
  have lb : Legal b := y.legal
  have c := x.card
  have eq (Z : (room Ω pos).Ray) (z : Z.Mild (peak G)) :
      Scale.sum (fun i => (a i).pair (Z.pull g⁻¹)) =ₐ[peak G] Scale.sum (fun i => (b i).pair Z) := by
    rw [← bank_perm (l := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (la J) ‹Plot x›)) (legal_auto (Ray.pull g⁻¹ Z) J)) p (fun i => (a i).pair (Z.pull g⁻¹))]
    (suffices q0 : ∀ (i : NSA.Obj.El Bank), AlmostEq (peak G) (Ray.pair (a (HEquiv.eval p i)) (Ray.pull g⁻¹ Z)) (Ray.pair (b i) Z) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q6 := instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        have q12 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Bank) (q3 : Plot q2) => have q5 := (fun (q4 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 Bank Bank p (q2 q4) :); have q7 := (@legal_auto _ _ _ q6 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Bank Bank) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Bank) Bank) p) q1 :); have q8 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q7 q3 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (la q1) (fun i => HEquiv.eval p (q2 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q5 q8) :); have q10 := (Plot.app (@Ray.legal_pair G κ C (room Ω pos) q1) q9 :); have q11 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room Ω pos)) (Ray.pull g⁻¹ Z) q1 :);
          (Plot.app q10 q11 :)
        have q13 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair (a
          (HEquiv.eval p i)) (Ray.pull g⁻¹ Z)) q12
        have q14 := @instSmallBankOfDeep _ qi1
        have q15 := @Scale.small_hFinite _ _ q14
        have q16 := @testable_sub _ (HFinset.pred (HFinset.univ Bank)) (@Scale.Small.testable _ _ q14)
        have q17 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q16
        have q18 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q14)
        have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ Bank))) (fun i => Ray.pair (a (HEquiv.eval p i)) (Ray.pull g⁻¹ Z)) q13
        have q25 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El Bank) (q22 : Plot q21) => have q23 := (Plot.app (@Ray.legal_pair G κ C (room Ω pos) q20) (Plot.app (lb q20) q22) :); have q24 := (@legal_auto _ _ _
          (@Ray.instAllLegal G κ C (room Ω pos)) Z q20 :); (Plot.app q23 q24 :)
        have q26 := @legal_fun (NSA.Obj.El Bank) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Bank) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair
          (b i) Z) q25
        have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Bank) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ Bank))) (fun i => Ray.pair (b i) Z) q26
        have q28 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@instSupportCount Bank (HFinset.univ Bank))
        have q29 := @Scale.instIsStrictOrderedRingR G
        have q30 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q15 q18
        have q31 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q15 (@Scale.Small.testable _ _ q14) q18
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false (peak G)) _ _ _ _ q19 q27 c q0)); intro i; rw [← slide]; exact (h i).pair_l z
  have m := pull_mild x.cal.mild g
  have ex := eq _ m
  simp only [←Ray.pull_mul,mul_inv_cancel,Ray.pull_self] at ex
  have formula := (X.pull g).d2_formula Y
  rw [Ray.pull_energy] at formula; unfold Ray.energy at formula
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Ray.d2 (Ray.pull g X) Y
   have q6 := @instSmallBankOfDeep _ qi1
   let q7 := Scale.sum fun i => Ray.pair (b i) (Ray.pull g X)
   let q8 := Ray.pair Y (Ray.pull g X)
   let q9 := q7 - q8
   let q10 := max q9 0
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q12 := Ray.pair (Ray.pull g X) Y
   let q13 := 2 * q12
   have q14 := Tropic.Op.scaleMul q4 2 q12 q13 1 2 rfl (Tropic.Op.castRow q4 2)
   let q15 := Tropic.Step.one q4
   let q16 := Tropic.Op.sub q4 q5 (Ray.pair X X + Ray.pair Y Y - q13)
   let q17 := Scale.sum fun i => Ray.pair (a i) X
   let q18 := q17 - q7
   let q19 := Scale.sum fun i => Ray.pair (a i) (Ray.pull g⁻¹ Y)
   let q20 := Scale.sum fun i => Ray.pair (b i) Y
   let q21 := q19 - q20
   let q22 := q19 - Ray.pair X (Ray.pull g⁻¹ Y)
   let q23 := max q22 0
   let q24 := Tropic.Op.sub q4 q23 q22
   let q25 := Tropic.Op.sub q4 q10 q9
   let q26 := Tropic.Op.sub q4 q12 (Ray.pair X (Ray.pull g⁻¹ Y))
   let q27 := Tropic.Op.sub q4 q8 q12
   let q28 : (Tropic.Basis q4) := { base := 55, env := Tropic.fork q4 12 (Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q15) fun h => q5)) (Tropic.fork q4 3 (fun h => Ray.pair X X)
                                      (Tropic.fork q4 4 (fun h => Ray.pair Y Y) fun h => Ray.pair X X + Ray.pair Y Y))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13) (Tropic.fork q4 7 (fun h => q12) fun h =>
                                      Ray.pair X X + Ray.pair Y Y - q13)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q7) fun h => q17)))) (Tropic.fork q4 19 (Tropic.fork q4 15
     (Tropic.fork q4 13 (fun h => q21) (Tropic.fork q4 14 (fun h => q20) fun h => q19)) (Tropic.fork q4 17 (Tropic.fork q4 16 (fun h => Ray.pair X X - q17) fun h => Ray.pair Y Y - q20) (Tropic.fork q4 18 (fun h => q22) fun h => Ray.pair X
     (Ray.pull g⁻¹ Y)))) (Tropic.fork q4 22 (Tropic.fork q4 20 (fun h => q24) (Tropic.fork q4 21 (fun h => q23) fun h => q9)) (Tropic.fork q4 24 (Tropic.fork q4 23 (fun h => q8) fun h => q25) (Tropic.fork q4 25 (fun h => q26) fun h =>
     q27)))) }
   have q29 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q28 6 q13 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 7 q12 55 rfl rfl) _ _ q14
   have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q28 _ _ (@Tropic.spot_intro q4 q28 8 _ 55 rfl rfl) q13 _ (Tropic.spot_intro q4 q28 6 q13 55 rfl rfl) _ _ (@Tropic.spot_intro q4 q28 5 _ 55 rfl rfl) (@Tropic.Op.subRow q4 _ q13))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 55 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 55 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
   have q32 := Tropic.Lin.radd q4 q28 q21 (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.spot_intro q4 q28 13 q21 55 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.spot_intro q4 q28 14 q20 55 rfl rfl) q19 (Tropic.Pack.spot
     (Nat.pow 55 15)) (Tropic.spot_intro q4 q28 15 q19 55 rfl rfl) (Tropic.Op.subRow q4 q19 q20)
   have q33 := Tropic.Lin.rzNeg q4 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) q32
   have q34 := Tropic.spot_intro q4 q28 3 (Ray.pair X X) 55 rfl rfl
   have q35 := Tropic.spot_intro q4 q28 16 (Ray.pair X X - q17) 55 rfl rfl
   have q36 := Tropic.Lin.radd _ _ _ _ q35 _ _ (Tropic.spot_intro q4 q28 12 q17 55 rfl rfl) _ _ q34 (Tropic.Op.subRow q4 (Ray.pair X X) q17)
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q28 _ (@Tropic.Lin.radd q4 q28 q16 _ (@Tropic.spot_intro q4 q28 9 q16 55 rfl rfl) _ _ (@Tropic.spot_intro q4 q28 8 _ 55 rfl rfl) q5 _ (@Tropic.spot_intro q4 q28 2 q5 55 rfl rfl)
     (@Tropic.Op.subRow q4 q5 _)) _ (@Tropic.Lin.radd q4 q28 q18 _ (@Tropic.spot_intro q4 q28 10 q18 55 rfl rfl) q7 _ (@Tropic.spot_intro q4 q28 11 q7 55 rfl rfl) q17 _ (@Tropic.spot_intro q4 q28 12 q17 55 rfl rfl)
     (@Tropic.Op.subRow q4 q17 q7))) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q36)
   have q38 := Tropic.spot_intro q4 q28 19 (Ray.pair X (Ray.pull g⁻¹ Y)) 55 rfl rfl
   have q39 := Tropic.Op.subRow q4 q19 (Ray.pair X (Ray.pull g⁻¹ Y))
   have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q28 18 q22 55 rfl rfl) _ _ q38 _ _ (Tropic.spot_intro q4 q28 15 q19 55 rfl rfl) q39
   have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzNeg q4 q28 _ (@Tropic.Lin.radd q4 q28 q24 _ (@Tropic.spot_intro q4 q28 20 q24 55 rfl rfl) q22 _ (Tropic.spot_intro q4 q28 18 q22 55 rfl rfl) q23 _
     (@Tropic.spot_intro q4 q28 21 q23 55 rfl rfl) (@Tropic.Op.subRow q4 q23 q22)))
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q28 _ _ (@Tropic.spot_intro q4 q28 17 _ 55 rfl rfl) q20 _ (Tropic.spot_intro q4 q28 14 q20 55 rfl rfl) _ _ (@Tropic.spot_intro q4 q28 4 _ 55 rfl rfl)
     (@Tropic.Op.subRow q4 _ q20)) _ q41
   have q43 := Tropic.Lin.radd q4 q28 q9 (Tropic.Pack.spot (Nat.pow 55 22)) (Tropic.spot_intro q4 q28 22 q9 55 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 55 23)) (Tropic.spot_intro q4 q28 23 q8 55 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 55 11))
     (Tropic.spot_intro q4 q28 11 q7 55 rfl rfl) (Tropic.Op.subRow q4 q7 q8)
   have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q28 24 q25 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 22 q9 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 0 q10 55 rfl rfl) (Tropic.Op.subRow q4 q10 q9)
   have q45 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzNeg _ _ _ q44)
   have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q28 26 q27 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 7 q12 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 23 q8 55 rfl rfl) (Tropic.Op.subRow q4 q8 q12)
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q28 _ (@Tropic.Lin.radd q4 q28 q26 _ (@Tropic.spot_intro q4 q28 25 q26 55 rfl rfl) _ _ q38 q12 _ (Tropic.spot_intro q4 q28 7 q12 55 rfl rfl) (@Tropic.Op.subRow q4 q12 _))) _ q46
   have q48 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q47)
   have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q37) _ q48
   have q50 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 _) formula)
   have q51 := Tropic.Lin.ofGood q4 q28 true q5 true q16 (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.spot_intro q4 q28 9 q16 55 rfl rfl) q50
   let q54 := Scale.res G (Scale.v polish)
   have q56 := @Iff.mp _ (¬Tropic.Cmp q4 q54 q15 q10) (@Iff.refl _) (@Bay.Score.le _ _ _ _ _ _ _ q6 _ _ y _ m)
   let q58 := Tropic.Step.two q4
   have q60 := @Iff.mp _ (¬Tropic.Cmp q4 q54 q15 q18) (@Iff.refl _) ex
   have q63 := Tropic.checked q4 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))))) 55 rfl rfl
   have q68 := Tropic.Lin.ofZero _ _ true q5 _ q49
   have q70 := Bay.Cal.mild (@Bay.Score.cal _ _ _ _ _ _ _ q6 _ _ y)
   have q71 := @Iff.mp _ (¬Tropic.Cmp q4 q54 q15 q21) (@Iff.refl _) (eq _ q70)
   have q82 := Tropic.spot_intro q4 q28 17 (Ray.pair Y Y - q20) 55 rfl rfl
   let q91 := Tropic.Step.zero q4
   have q92 := Tropic.Lin.ofGood q4 q28 true q5 false q24 (Tropic.Pack.spot (Nat.pow 55 20)) (Tropic.spot_intro q4 q28 20 q24 55 rfl rfl) (Tropic.Op.maxX q4 q22 q91)
   have q96 := Tropic.Lin.ofGood q4 q28 true q5 false q25 (Tropic.Pack.spot (Nat.pow 55 24)) (Tropic.spot_intro q4 q28 24 q25 55 rfl rfl) (Tropic.Op.maxX q4 q9 q91)
   have q97 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q12 _) (@slide G κ C Ω qi2 qi3 qi4 V pos g X Y))
   have q98 := Tropic.Lin.ofGood q4 q28 true q5 false q26 (Tropic.Pack.spot (Nat.pow 55 25)) (Tropic.spot_intro q4 q28 25 q26 55 rfl rfl) q97
   have q99 := @Ray.pair_comm G κ C (room Ω pos) Y (Ray.pull g X)
   have q100 := @Iff.mp _ (Tropic.Good q4 false false q27) (Tropic.Op.eqSub q4 q8 q12) q99
   have q101 := Tropic.Lin.ofGood q4 q28 true q5 true q27 (Tropic.Pack.spot (Nat.pow 55 26)) (Tropic.spot_intro q4 q28 26 q27 55 rfl rfl) (Tropic.Step.of_zero _ _ true q100)
   have q102 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 25)) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 26))) q101
   have q103 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 24)) q96 _ q102
   have q106 := @Ray.d2_nonneg G κ C (room Ω pos) (Ray.pull g X) Y
   have q113 := Tropic.checked q4 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))))) 55 rfl rfl
   have q115 := fun (q1 : ¬Ray.Near (peak G) (Ray.pull g X) Y) => have q55 := (fun (q53 : ¬Tropic.Cmp q4 q54 q15 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q53) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55)
     (Tropic.Step.cmp_z _ _ _ _ q56) :); have q61 := (Tropic.Mag.weak q4 q28 q54 q54 q15 (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.spot_intro q4 q28 1 q15 55 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 55 2))
     (Tropic.spot_intro q4 q28 2 q5 55 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.rootMark q4 q54) :); have q65 := (fun (q52 : Tropic.Promo q4 true q5 q18) =>
     have q59 := (Tropic.Step.cmp_link _ q58 _ _ (Tropic.Step.promo_cmp _ _ _ _ q52) q57 :); have q62 := (Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q4 q28 2 q5 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 10 q18 55 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q52) q57 (Tropic.Mag.twoMark q4 q54) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 10 q18 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q15 55 rfl rfl) q60 q59 _
     (Tropic.Mag.plus _ _ _ _ q61 _ q62) q63 :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofNotPromo q4 q28 q5 true q18 (Tropic.Pack.spot (Nat.pow 55 10)) (Tropic.spot_intro q4 q28 10 q18 55 rfl rfl) q65 :);
     have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))) q66 :); have q74 := (fun (q69 : Tropic.Promo q4 false q5 q21) =>
     have q72 := (Tropic.Step.cmp_link _ q58 _ _ (Tropic.Step.promo_cmp _ _ _ _ q69) q57 :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 13 q21 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q15 55 rfl rfl) q71 q72 _
     (@Tropic.Mag.plus q4 q28 q54 _ q61 _ (@Tropic.Mag.weak q4 q28 q54 q58 q5 _ (Tropic.spot_intro q4 q28 2 q5 55 rfl rfl) q21 _ (Tropic.spot_intro q4 q28 13 q21 55 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q69) q57
     (Tropic.Mag.twoMark q4 q54))) (@Tropic.checked q4 q28 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :); have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q28 13 q21 55 rfl rfl) q74 :); have q78 := (fun
     (q76 : Tropic.Promo q4 true q5 (Ray.pair X X - q17)) => have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q4 q28 1 q15 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Bay.Score.eq G κ C _ _ F _ q6 a X x X
     (@Bay.Score.cal G κ C _ _ F _ q6 a X x))) (@Tropic.Step.cmp_link q4 q58 q5 _ (@Tropic.Step.promo_cmp q4 q5 _ _ q76) q57) _ (@Tropic.Mag.plus q4 q28 q54 _ q61 _ (@Tropic.Mag.weak q4 q28 q54 q58 q5 _
     (Tropic.spot_intro q4 q28 2 q5 55 rfl rfl) _ _ q35 (@Tropic.Step.promo_cmp q4 q5 _ _ q76) q57 (Tropic.Mag.twoMark q4 q54))) (@Tropic.checked q4 q28 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q81 := (fun
     (q79 : Tropic.Promo q4 true q5 (Ray.pair Y Y - q20)) => have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q28 17 _ 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q15 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Bay.Score.eq G κ C _ _ F _ q6 b Y y Y (@Bay.Score.cal _ _ _ _ _ _ _ q6 _ _ y))) (@Tropic.Step.cmp_link q4 q58 q5 _ (@Tropic.Step.promo_cmp q4 q5 _ _ q79) q57) _ (@Tropic.Mag.plus q4 q28 q54 _ q61 _
     (@Tropic.Mag.weak q4 q28 q54 q58 q5 _ (Tropic.spot_intro q4 q28 2 q5 55 rfl rfl) _ _ (@Tropic.spot_intro q4 q28 17 _ 55 rfl rfl) (@Tropic.Step.promo_cmp q4 q5 _ _ q79) q57 (Tropic.Mag.twoMark q4 q54)))
     (@Tropic.checked q4 q28 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q35 q78) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 55 17))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q82 q81) :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 13)) q75 _ q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q68 _ q67) _ q84 :); have q89 := (fun (q86 : Tropic.Promo q4 true q5 q23) => have q87 := (Tropic.Step.cmp_link _ q58 _ _ (Tropic.Step.promo_cmp _ _ _ _ q86) q57 :);
     have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 21 q23 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q15 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Bay.Score.le G κ C _ _ F _ q6 a X x _
     (@pull_mild G κ C Ω qi2 qi3 qi4 V pos _ Y q70 _))) q87 _ (@Tropic.Mag.plus q4 q28 q54 _ q61 _ (@Tropic.Mag.weak q4 q28 q54 q58 q5 _ (Tropic.spot_intro q4 q28 2 q5 55 rfl rfl) q23 _ (Tropic.spot_intro q4 q28 21 q23 55 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q86) q57 (Tropic.Mag.twoMark q4 q54))) (@Tropic.checked q4 q28 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofNotPromo q4 q28 q5 true q23 (Tropic.Pack.spot (Nat.pow 55 21))
     (Tropic.spot_intro q4 q28 21 q23 55 rfl rfl) q89 :); have q108 := (fun (q105 : Tropic.Good q4 true true q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q56)
     (Tropic.Step.sign_zero q4 q5 q106 q105) :); have q110 := (fun (q2 : ¬Tropic.Promo q4 true q5 q10) => have q93 := (Tropic.Lin.ofNotPromo q4 q28 q5 true q10 (Tropic.Pack.spot (Nat.pow 55 0))
     (Tropic.spot_intro q4 q28 0 q10 55 rfl rfl) q2 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 20)) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))) q93 :); have q95 := (Tropic.Lin.plus q4 q28 true q5
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))) q90 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0)))) q94 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ q85 _
     (Tropic.Lin.plus _ _ _ _ _ q95 _ q103) :); (Tropic.Lin.finish q4 q28 true q5 true (Tropic.Pack.spot (Nat.pow 55 2)) (@Tropic.spot_intro q4 _ 2 q5 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 8))
     (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 10)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.spot
     (Nat.pow 55 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 20)) (Tropic.Pack.spot (Nat.pow 55 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 22)) (Tropic.Pack.spot (Nat.pow 55 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 24)) (Tropic.Pack.spot (Nat.pow 55 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 25))
     (Tropic.Pack.spot (Nat.pow 55 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 26)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 23)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 21))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 55 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 24)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 25)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 26))))))) q104 0 (@Tropic.checked q4 q28 _ 55 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110) :); have q112 := (Tropic.Mag.weak _ _ _ q58 _ _
     (Tropic.spot_intro q4 q28 2 q5 55 rfl rfl) _ _ (Tropic.spot_intro q4 q28 0 q10 55 rfl rfl) q111 q57 (Tropic.Mag.twoMark q4 q54) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q10 55 rfl rfl) _ _
     (Tropic.spot_intro q4 q28 1 q15 55 rfl rfl) q56 (Tropic.Step.cmp_link _ q58 _ _ q111 q57) _ (Tropic.Mag.plus _ _ _ _ q61 _ q112) q113 :); (Tropic.Mag.finish _ _ q114 :)
   exact Classical.byContradiction q115)

namespace Deck
variable {d : Deck (room Ω pos)} {u v : Pairing}

/-- Singleton wave match. -/
def Spot (d : Deck (room Ω pos)) (g : HPerm Ω) (u v : Pairing) :=
  ∀ s, (d.x u s).pull g ≈ᵣ[peak G] d.x v s

theorem Spot.a (e : d.Spot g u v) (c s) :
    (d.a u c s).pull g ≈ᵣ[peak G] d.a v c s := by
  unfold Deck.a; rw [Ray.bend_pull]; exact (e _).bendZ (dial_tame _ _) ((d.x_wave ..).fst.pull _) (d.x_wave ..).fst

theorem Spot.X (e : d.Spot g u v) (s) :
    (d.X u s).pull g ≈ᵣ[peak G] d.X v s := by
  unfold Deck.X; rw [Gain.pull]; exact cool.near (e s)

theorem Spot.Wind (e : d.Spot g u v) (s) :
    (d.Wind u s).pull g ≈ᵣ[peak G] d.Wind v s := by
  unfold Deck.Wind; rw [Gain.pull]; exact dry.near (e.a variance s)

/-- Covariance of programs under permutation symmetry. -/
theorem Plays.spin (a : d.Plays) (b b' : Bit) (q q' : Page) (s) (p : HPerm Bank)
    (x : ∀ i, d.Spot g (ipair b (p i)) (ipair b' i)) (matchup : ∀ i, q (p i) = q' i) :
    (d.path b q s N).pull g ≈ᵣ[peak G] d.path b' q' s N := by
  refine spin_score (a.score ..) (a.score ..) p ?_
  intro i; unfold atom; rw [matchup]; exact (x i).a _ _

/-- If past matched, prefix unchanged. -/
theorem Plays.hold (a : d.Plays) (b q s) {j} (lt : j ≤ N)
    (x : ∀ i, hval i < j → d.Spot g (ipair b i) (ipair b i)) :
    (d.path b q s j).pull g ≈ᵣ[peak G] d.path b q s j := by
  refine spin_score (a.score_at _ _ _ lt) (a.score_at _ _ _ lt) 1 ?_
  intro i; rw [HPerm.one_apply]; unfold Fold.mask; split
  · exact (x i (by assumption)).a _ _
  · rw [Ray.zero_pull]

/-- Exchangeability of both sides jointly. -/
def Even (d : Deck (room Ω pos)) :=
  ∀ p : HPerm Pairing, ∃ g, ∀ u, d.Spot g (p u) u

/-- Live side only. -/
def Free (d : Deck (room Ω pos)) :=
  ∀ p : HPerm Bank, ∃ g, ∀ i, d.Spot g (ipair live (p i)) (ipair live i)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
