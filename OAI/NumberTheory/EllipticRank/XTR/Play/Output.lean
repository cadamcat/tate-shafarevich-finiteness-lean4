-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Accent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

variable {I : NSA.Obj.{0}} [HFinite I]

/-- Get sample from lanes, compatible with relay. -/
structure Sampling (act : HPerm (Packet I) → HPerm Ω) where
  roll : Lane I lanes → Ω
  legal : Legal roll
  mean {H : Scale} (t : Ω → H.R) (l : Legal t) :
    ravg (fun x => t (roll x)) = ravg t
  follows (g x) : roll (relay g x) = act g (roll x)


variable {act : HPerm (Packet I) → HPerm Ω}

omit [Deep G] in
theorem Sampling.score (r : Sampling act) (X Y : (room Ω pos).Ray) (a) :
    (ravg (fun x => (X (r.roll x)).tail (Y (r.roll x)) a ^2)) / V.dim =
      X.tail2 Y a := by
  unfold Ray.tail2 Lab.mean; rw [room_mass]
  rw [r.mean (fun w => (X w).tail (Y w) a ^2) (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Flag.legal_tail J) (Plot.app ((room Ω pos).legal_V J) ‹Plot x›))
    (Plot.app (Plot.app (Ray.legal_val J) (legal_auto X J)) ‹Plot x›)) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto Y J)) ‹Plot x›)) (legal_auto a J)))]

theorem Sampling.d (r : Sampling act) (g) (X Y : (room Ω pos).Ray)
    (e : X.pull (act g) ≈ᵣ[aim G] Y) :
    accuracy.Tiny (ravg (fun x => (X (r.roll (relay g x))).d (Y (r.roll x)) ^2) / V.dim).val := by
  have eq : ravg (fun x => (X (r.roll (relay g x))).d (Y (r.roll x)) ^2) / V.dim =
      (X.pull (act g)).d2 Y := by
    unfold Ray.d2 Lab.mean; rw [room_mass]
    conv_rhs => rw [← r.mean _ (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Obj.Flag.legal_d J) (Plot.app ((room Ω pos).legal_V J) ‹Plot x›)) (Plot.app (Plot.app (Ray.legal_val J)
      (legal_auto (Ray.pull (act g) X) J)) ‹Plot x›)) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto Y J)) ‹Plot x›)))]
    congr 2
    funext x; rw [r.follows]; rfl
  rw [eq]; (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2 qi3 qi4 _
            let q2 := Scale.R.val (Ray.d2 (Ray.pull (act g) X) Y)
            let q3 := Scale.v accuracy
            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
            let q7 := Tropic.Step.one q6
            let q9 := Q 503000000
            have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q9 true q8)
            have q12 := Tropic.Step.cmp_link q6 q3 q9 q7 (@And.right _ _ (@QS_cmp _)) q11
            have q13 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 510000000 rfl
            have q14 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 510000000) q7) (@Iff.refl _) (Q_gap q13)
            let q15 := Scale.R.val (Scale.res G q3)
            let q16 := q3 - q15
            let q17 := Tropic.Step.cost q6 q3
            have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q19 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3) fun h => Q 510000000)))
                                               (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => 2) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 2 q3) (Tropic.fork q6 8 (fun h => q15) fun h => Tropic.Step.cost q6 q15))) }
            have q20 := Tropic.spot_intro q6 q19 4 (Q 510000000) 11 rfl rfl
            have q21 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q9 (Scale.v G))
            have q22 := Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q21)
            have q23 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
            have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ q20 q14 q12 _ q22 q23
            let q26 := Tropic.Step.two q6
            have q29 := fun (q27 : Tropic.Cmp q6 q15 q7 q2) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q27)
            have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl)
            have q34 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q33)
            have q37 := fun (q35 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q35)
            have q43 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q9 (Scale.v G))
            have q46 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 6 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
              (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 7 _ 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 6 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
            have q48 := Tropic.spot_intro q6 q19 7 (Tropic.Op.sub q6 2 q3) 11 rfl rfl
            have q49 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q3)) (Tropic.Op.leSub q6 2 q3) (Scale.two_le (QS 503000000))
            have q52 := fun (q45 : ¬Tropic.Promo q6 true q7 q3) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) q45 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 11 3))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q48 q49) :);
              (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1)
                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q50) 1 (@Tropic.checked q6 q19 _ 11 rfl rfl)
                 (Tropic.Step.pos_one q6) :)
            have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
            have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q26 _ _ q53 q12)
              (@Tropic.Mag.leftMark q6 _ q9 _ q21)
            have q78 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q52)
            have q83 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q33)
            have q84 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl)
            have q87 := fun (q1 : ¬Scale.Tiny accuracy q2) => have q31 := (fun (q30 : ¬Tropic.Cmp q6 q3 q7 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q12 :);
              have q42 := (fun (q25 : Tropic.Cmp q6 q26 q17 q7) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q25 q37 (Tropic.Mag.twoMark q6 q15) :);
              have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q38) (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
              (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 5 q2 11 rfl rfl) (Classical.byContradiction q31) q12 q39 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 5 q2 11 rfl rfl) _ _
              (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q29 q32 _ q40 (@Tropic.checked q6 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q44 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) _ _
              (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q42) q37 q43 :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.negUnit q6 q19 _ (@Tropic.Mag.ofOne q6 q19 _
              (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q44 _ q54) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) _ q55 (@Tropic.checked q6 q19 _ 11 rfl rfl) :);
              have q57 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q6 q19 _ q26 q3 _ (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) q17 _
              (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) (@Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_link _ q26 _ _ q53 q12) q43) :); have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 _ _ (@Tropic.Mag.ofOne q6 q19 _
              (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl))) _ q58 :); have q62 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _
              (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) q4 q12 _ q59 (@Tropic.checked q6 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q60) :) :); have q63 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3)
              (Classical.byContradiction q62) :); have q64 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q16) (@Iff.refl _) q63 :); have q73 := (fun (q66 : Tropic.Promo q6 true q3 q15) => have q67 := (Tropic.Mag.weak _ _ _ q26 _ _
              (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 8 q15 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q66) (Tropic.Step.cmp_link _ q26 _ _ q53 q12) (Tropic.Mag.twoMark q6 q15) :);
              have q68 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q19 q15 q26 q15 _ (Tropic.spot_intro q6 q19 8 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 9 _ 11 rfl rfl) (@Tropic.Step.cost_lb q6 q15)
              (@Tropic.Step.cmp_link q6 q26 q3 q15 (@Tropic.Step.promo_cmp q6 q3 q15 _ q66) (Tropic.Step.cmp_link _ q26 _ _ q53 q12)) (Tropic.Mag.twoMark q6 q15)) _ q67 :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q19 q15 _
              (@Tropic.Mag.weak q6 q19 q15 q26 q17 _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q42) q37 (Tropic.Mag.twoMark q6 q15)) _
              (@Tropic.Mag.marked q6 q19 q15 q15 _ (@Tropic.spot_intro q6 q19 9 _ 11 rfl rfl) (@Tropic.Mag.rootMark q6 q15))) _ q68 :); have q70 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) _ q69
              (@Tropic.checked q6 q19 _ 11 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 5 q2 11 rfl rfl) (Classical.byContradiction q31) q12 q70 :);
              have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 5 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 11 rfl rfl) q29 q32 _ q71 (@Tropic.checked q6 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :);
              have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 8 q15 11 rfl rfl) q73 :); have q80 := (fun (q65 : ¬Tropic.Promo q6 true q3 q16) => have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
              (Tropic.spot_intro q6 q19 0 q16 11 rfl rfl) q65 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q75 :);
              have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q3 _ (@Tropic.Lin.radd q6 q19 q16 _ (@Tropic.spot_intro q6 q19 0 q16 11 rfl rfl) q15 _ (@Tropic.spot_intro q6 q19 8 q15 11 rfl rfl) q3 _
              (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) (@Tropic.Op.subRow q6 q3 q15))) _ q76 :); (Tropic.Lin.finish q6 q19 true q3 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q77 0 (@Tropic.checked q6 q19 _ 11 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80) :);
              have q82 := (Tropic.Step.cmp_link _ q26 _ _ q81 (Tropic.Step.cmp_link _ q26 _ _ q53 q12) :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ (@Tropic.Mag.plus q6 q19 _ _
              (@Tropic.Mag.weak q6 q19 _ q26 q17 _ (Tropic.spot_intro q6 q19 2 q17 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q42) q37 (@Tropic.Mag.twoMark q6 _)) _
              (@Tropic.Mag.weak q6 q19 _ q26 q3 _ (Tropic.spot_intro q6 q19 3 q3 11 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 0 q16 11 rfl rfl) q81 (Tropic.Step.cmp_link _ q26 _ _ q53 q12) (@Tropic.Mag.twoMark q6 _))) :);
              have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q64 q82 _ q85 (@Tropic.checked q6 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :)
            exact Classical.byContradiction q87)

/-- Output requirement at given menu. -/
def Show (P : Recipient C) (menu : Menu I) :=
  ∃ (V : C.Obj) (ok : V.Sub → Prop) (cert : Cert V accuracy certRadius lanes menu),
    P V ok ∧ 0 < V.dim ∧ ∀ v l t, ok ((cert.flag v l).cut t)

namespace Deck

/-- Cert from final-deck properties. -/
theorem output {P : Recipient C} {menu : Menu I} {e : Seats I}
    {d : Deck (room Ω pos)} {f : Fuel} {ok : V.Sub → Prop}
    (l : d.Late f) (free : d.Free) (box : d.Box maxRad)
    (want : P V ok) (safe : d.Safe (fun _ => ok))
    (h : Seating e) (ac : d.Accent e menu act) (r : Sampling act) :
    Show P menu := by
  refine ⟨V,ok,?_,want,pos,?_⟩
  · exact {
      flag := fun v x => d.field e f v (r.roll x)
      legal := by exact fun I_1 => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (Plot.app (Ray.legal_val J_1) (Plot.app (legal_field d e f J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1)
                    (plot_id J_1))))) (Plot.app (r.legal J_1) ‹Plot x_1›)
      zero x := by rw [field, if_pos rfl]; rfl
      box _ _ := box.field ..
      law := by
        intro v w a mv mw ma
        rw [r.score]
        exact l.field free h mv mw ma
      cov := fun _ g => r.d (sew g) _ _
        ((l.rotates e g _ (ac.rotate g) _).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 _ _ _ _ _ _
                                                     let q2 := Scale.v accuracy
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.one q5
                                                     let q8 := Q 503000000
                                                     have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q5 q8 true q7)
                                                     have q11 := Tropic.Step.cmp_link q5 q2 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                                     let q13 := Scale.v polish
                                                     let q14 := Scale.R.val (Scale.res G q13)
                                                     let q15 := Scale.R.val (Scale.res G q2)
                                                     let q17 := q2 - q15
                                                     let q18 := Tropic.Step.cost q5 q13
                                                     let q19 := q13 - q14
                                                     have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q21 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q17) (Tropic.fork q5 1 (fun h => q6) fun h => q15)) (Tropic.fork q5 3
                                                                                        (fun h => q2) (Tropic.fork q5 4 (fun h => q18) fun h => Tropic.Step.cost q5 q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q14) (Tropic.fork q5 7
                                                       (fun h => q13) fun h => Q 509000000)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q19) fun h => Q 510000000) (Tropic.fork q5 11 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2))) }
                                                     let q24 := Tropic.Step.two q5
                                                     have q25 := Tropic.spot_intro q5 q21 8 (Q 509000000) 11 rfl rfl
                                                     have q26 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
                                                     have q27 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q26)
                                                     have q32 := Tropic.spot_intro q5 q21 10 (Q 510000000) 11 rfl rfl
                                                     have q33 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q33)
                                                     have q35 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                                                     have q36 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rightMark _ _ _ _ q35)
                                                     have q37 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) 11 rfl rfl
                                                     have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q32 q34 q11 _ q36 q37
                                                     have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl)
                                                     have q41 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                     have q44 := fun (q42 : Tropic.Good q5 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
                                                     have q49 := fun (q39 : Tropic.Cmp q5 q24 q18 q6) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q39 q44 (Tropic.Mag.twoMark q5 q8) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _
                                                       (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q5 q21 _ 11 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.right _ _
                                                       (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27) q46 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q25 q27 q11 _ q47
                                                       (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :)
                                                     have q50 := Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.cost_ub _ _ q49) q44
                                                     have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q50
                                                       (@Tropic.Mag.leftMark q5 _ _ _ q35)
                                                     have q54 := fun (q31 : ¬Tropic.Cmp q5 (Scale.v G) q13 q6) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q31 q11 _ q51 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q52) :)
                                                     have q55 := Tropic.Op.impApp _ _ (@Scale.res_approx G q13) (Classical.byContradiction q54)
                                                     have q56 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q19) (@Iff.refl _) q55
                                                     have q57 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q40)
                                                     have q58 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl)
                                                     have q61 := fun (q30 : Tropic.Cmp q5 q24 q13 q19) => have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q58) _ (@Tropic.Mag.plus q5 q21 _ _
                                                       (@Tropic.Mag.weak q5 q21 _ q24 q18 _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q44
                                                       (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q24 q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q30 q50
                                                       (@Tropic.Mag.twoMark q5 _))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q56
                                                       (Tropic.Step.cmp_link _ _ _ _ q30 q50) _ q59 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :)
                                                     have q62 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q61
                                                     have q66 := fun (q28 : ¬Tropic.Cmp q5 q24 q13 q14) => have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) q28 :);
                                                       have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q62 :);
                                                       have q64 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q13 _ (@Tropic.Lin.radd q5 q21 q19 _ (@Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q14 _
                                                       (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (@Tropic.Op.subRow q5 q13 q14))) _ q63 :);
                                                       (Tropic.Lin.finish q5 q21 false q13 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) q64 0 (@Tropic.checked q5 q21 _ 11 rfl rfl) q50 :)
                                                     have q67 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q50
                                                     have q68 := Tropic.spot_intro q5 q21 5 (Tropic.Step.cost q5 q14) 11 rfl rfl
                                                     have q69 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 q14)
                                                     have q70 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q5 q14) q67 q69
                                                     have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q14 _ (@Tropic.spot_intro q5 q21 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ q8 q14 (@Tropic.Mag.rootMark q5 _))) _ q70
                                                     have q72 := Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q24 q18 _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) q13 _
                                                       (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q44 q69) _ (@Tropic.Mag.weak q5 q21 _ q24 q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q14 _
                                                       (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) (Classical.byContradiction q66) q50 q69))
                                                     have q73 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _ q72 (@Tropic.checked q5 q21 _ 11 rfl rfl)
                                                     have q74 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27) q73
                                                     have q75 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
                                                     have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q25 q27 q11 _ q74 q75
                                                     have q82 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 11 _ 11 rfl rfl) q6 _
                                                       (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 12 _ 11 rfl rfl) q2 _
                                                       (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 11 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                     have q84 := Tropic.spot_intro q5 q21 12 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                                                     have q85 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 503000000))
                                                     have q88 := fun (q81 : ¬Tropic.Promo q5 true q6 q2) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q81 :);
                                                       have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12)))
                                                       (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q84 q85) :); (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                         (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot
                                                                                                         (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q86) 1
                                                                                                         (@Tropic.checked q5 q21 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                     have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
                                                     have q96 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q17 _ (@Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) q15 _
                                                       (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q15)))
                                                     have q105 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                     have q107 := fun (q1 : ¬Grow (peak G) (aim G) 1) => have q16 := (fun (q12 : Tropic.Cmp q5 q14 q15 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q12) :);
                                                       have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@Scale.R.mod G (Scale.res G q2))
                                                       (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q80 := (fun (q23 : Tropic.Cmp q5 q24 q15 q2) => have q77 := (Tropic.Mag.plus _ _ _ _
                                                       (@Tropic.Mag.weak q5 q21 _ q8 q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                       (@Tropic.Step.cmp_link q5 q24 q15 q2 q23 (Tropic.Step.cmp_z _ _ _ _ q16)) (@Tropic.Mag.leftMark q5 _ q8 q14 (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.weak q5 q21 _ q24 q15 _
                                                       (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q23 (Tropic.Step.cmp_z _ _ _ _ q16) q69) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q16 q11 _ q77 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                       (Tropic.Mag.joinOut _ _ _ _ q76 q78) :) :); have q90 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q80 (Tropic.Step.cmp_link _ q24 _ _ q89 q11) :); have q92 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
                                                       have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) q3 q11 _ (Tropic.Mag.plus _ _ _ _ q22 _ q90)
                                                       (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q92) :);
                                                       have q94 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q17) (@Iff.refl _) q93 :); have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q80 :);
                                                       have q101 := (fun (q95 : ¬Tropic.Cmp q5 q24 q15 q17) => have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) q95 :);
                                                       have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q97 (Tropic.Pack.spot (Nat.pow 11 0)) q98 :); (Tropic.Lin.finish q5 q21 false q15 true
                                                       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                       (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot
                                                       (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0 (@Tropic.checked q5 q21 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q16) :) :); have q102 := (Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q16) :); have q103 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q16 q11 :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                       have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q94 q102 _
                                                       (Tropic.Mag.plus _ _ _ _ q103 _ q104) q105 :); (Tropic.Mag.finish _ _ q106 :)
                                                     exact Classical.byContradiction q107)))
      keep_pos := fun s g m k => r.d g _ _
        (by simpa only [sign_plus] using l.keeps e (act g) s plus (ac.plus g m s k))
      keep_neg := fun s g m k => r.d g _ _
        (by simpa only [sign_minus] using l.keeps e (act g) s minus (ac.minus g m s k))
    }
  · intro v x t; exact safe.field e f v _ t

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
