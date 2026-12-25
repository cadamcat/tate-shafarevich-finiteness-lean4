-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open Heat _root_.OAI.NumberTheory.RankCircuits.Normal

namespace Deck

variable {d : Deck (room Ω pos)}
variable {f : Fuel} {g : Gain} {v : Weights} {n : ℕˢ} {sd a : ℝˢ}

set_option maxHeartbeats 4000000 in
/-- Compare hot energies along walk; total change tiny through accuracy.
Thus can compute final energy even removing residual blur
(tiny distance, now know energy moderate). Gives squared-tail law. -/
theorem Late.clt (l : d.Late f) (free : d.Free) (w : Walk f g v n sd)
    (m : accuracy.Mod a) (b : Bit) :
    ((d.line g v b N).tail2 0 (G.res a)).val =ₐ[accuracy.v] htail sd a ^2 := by
  let H (i) := hot G a (blur f g v i) m (w.soft i)
  let F (i) := (d.line g v b i).bend (H i)
  have soft (i) : (H i).Gentle (aim G) 1 := hotSoft _ _ _ _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 _ _ _
                                                                   let q2 := Scale.v accuracy
                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                   let q6 := Tropic.Step.one q5
                                                                   let q8 := Q 503000000
                                                                   have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _
                                                                     (@Q_large _)) (Tropic.Step.of_zero q5 q8 true q7)
                                                                   have q11 := Tropic.Step.cmp_link q5 q2 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                                                   have q12 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 510000000 rfl
                                                                   have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q12)
                                                                   let q14 := Scale.R.val (Scale.res G q2)
                                                                   let q15 := q2 - q14
                                                                   let q16 := Tropic.Step.cost q5 q2
                                                                   have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 4 (Q 510000000) 9 rfl rfl
                                                                   have q18 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 1 q6 9 rfl rfl
                                                                   have q19 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                                                                   have q20 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q19)
                                                                   have q21 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 9 4))))) 9 rfl rfl
                                                                   have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q17 q13 q11 _ q20 q21
                                                                   let q24 := Tropic.Step.two q5
                                                                   have q27 := fun (q25 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q25)
                                                                   have q31 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 3 q16 9 rfl rfl
                                                                   have q36 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 2 q2 9 rfl rfl
                                                                   have q37 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                                                                   have q52 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 5 q14 9 rfl rfl
                                                                   have q53 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 6 (Tropic.Step.cost q5 q14) 9 rfl rfl
                                                                   have q59 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 0 q15 9 rfl rfl
                                                                   have q67 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4
                                                                     (Tropic.fork q5 3 (fun h => q16) fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                                                                   have q69 := fun (q1 : ¬Grow (Scale.R.val (aim G)) q2 1) => have q35 := (fun (q23 : Tropic.Cmp q5 q24 q16 q6) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (@Tropic.spot_intro q5 _ 3 q16 9 rfl rfl) _ _ q18 q23 q27 (Tropic.Mag.twoMark q5 q14) :); have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _
                                                                     (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q18))) _ q28 :); have q30 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q16 9 rfl rfl) _ q29
                                                                     (@Tropic.checked q5 _ _ 9 rfl rfl) :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q31 q30) _ (@Tropic.Mag.weak q5 _ q14 q24 q2 _
                                                                     (@Tropic.spot_intro q5 _ 2 q2 9 rfl rfl) q16 _ q31 (@Tropic.Step.cost_lb q5 q2) (@Tropic.Step.cmp_z q5 q14 q2 q6 q1) (Tropic.Mag.twoMark q5 q14)) :);
                                                                     have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q32 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _
                                                                     (@Tropic.spot_intro q5 _ 2 q2 9 rfl rfl) q1 q11 _ q33 (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :);
                                                                     have q38 := (Tropic.Mag.weak _ _ _ q24 _ _ q31 _ _ q36 (Tropic.Step.cost_ub _ _ q35) q27 q37 :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _
                                                                     (@Tropic.Mag.weak q5 _ _ q8 q2 _ q36 q6 _ q18 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_z q5 q14 q2 q6 q1) (@Tropic.Mag.leftMark q5 _ q8 _ q19)) :);
                                                                     have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q18))) _ q39 :);
                                                                     have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q16 9 rfl rfl) _ q40 (@Tropic.checked q5 _ _ 9 rfl rfl) :); have q42 := (Tropic.Mag.plus _ _ _ _
                                                                     (Tropic.Mag.marked _ _ _ _ _ q31 q41) _ (@Tropic.Mag.weak q5 _ _ q24 q2 _ q36 q16 _ q31 (@Tropic.Step.cost_lb q5 q2) (@Tropic.Step.cmp_z q5 q14 q2 q6 q1) q37) :);
                                                                     have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q42 :); have q46 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
                                                                     have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 2 q2 9 rfl rfl) q3 q11 _ q43 (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                     (Tropic.Mag.joinOut _ _ _ _ q22 q44) :) :); have q47 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q46) :); have q48 := (@Iff.mp _
                                                                     (¬Tropic.Cmp q5 (Scale.v G) q6 q15) (@Iff.refl _) q47 :); have q58 := (fun (q50 : Tropic.Cmp q5 q24 q2 q14) => have q51 := (Tropic.Step.cmp_link _ _ _ _ q50
                                                                     (Tropic.Step.cmp_z q5 q14 q2 q6 q1) :); have q54 := (Tropic.Mag.weak _ _ _ q24 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q5 q14) q51 (Tropic.Mag.twoMark q5 q14) :);
                                                                     have q55 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ q52 q50 (Tropic.Step.cmp_z q5 q14 q2 q6 q1) (Tropic.Mag.twoMark q5 q14) :); have q56 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.plus q5 _ q14 _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ (@Tropic.Mag.marked q5 _ q14 q14 _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl)
                                                                     (@Tropic.Mag.rootMark q5 q14))) _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q36 q1 q11 _ q56
                                                                     (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q63 := (fun (q49 : ¬Tropic.Cmp q5 q24 q2 q15) => have q60 := (Tropic.Lin.plus _ _ _ _
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q52 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))
                                                                     (Tropic.Lin.ofSmall _ _ false _ true _ _ q59 q49) :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ q15 _
                                                                     (@Tropic.spot_intro q5 _ 0 q15 9 rfl rfl) q14 _ (@Tropic.spot_intro q5 _ 5 q14 9 rfl rfl) q2 _ q36 (@Tropic.Op.subRow q5 q2 q14))) _ q60 :); (Tropic.Lin.finish q5
                                                                     ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q15) (Tropic.fork q5 1 (fun h => q6) fun h => q2)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q16)
                                                                     fun h => Q 510000000) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) false q2 true (Tropic.Pack.spot (Nat.pow 9 2)) q36 (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q61 0 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                                                     (Tropic.Step.cmp_z q5 q14 q2 q6 q1) :) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) (Tropic.Step.cmp_z q5 q14 q2 q6 q1) :);
                                                                     have q65 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q18 _ _ q36 q1 q11 :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ q59 (Classical.byContradiction q63)
                                                                     (Tropic.Step.cmp_z q5 q14 q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ q18 q48 q64 _
                                                                     (Tropic.Mag.plus _ _ _ _ q65 _ q66) q67 :); (Tropic.Mag.finish _ _ q68 :)
                                                                   exact Classical.byContradiction q69))
  have bridge : (F n).energy =ₐ[aim G] (F 0).energy :=
    tiny_span w.le w.size (fun j => (F j).energy)
      (by unfold F H; exact fun I => plot_fun fun J r x a_1 => Plot.app (Ray.legal_energy J) (Plot.app (Plot.app (Ray.legal_bend J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_line d J) (legal_auto g J)) (legal_auto v J))
        (legal_auto b J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hot G J) (legal_auto a J)) (Plot.app (Plot.app (Plot.app (legal_blur f J) (legal_auto g J)) (legal_auto v J)) ‹Plot x›)) (plot_proof fun i => m))
        (plot_proof fun i => Walk.soft w (x i))))) (l.step free w m b)
  let O := (0 : (room Ω pos).Ray).bend (H 0)
  have oz : O ≈ᵣ[aim G] F 0 :=
    ((l.plays.line g v b).zero.symm.mono (by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 _ _ _
                                              let q2 := Scale.v accuracy
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := Tropic.Step.one q5
                                              have q7 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
                                              let q8 := Q 503000000
                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
                                              let q10 := Scale.v polish
                                              have q11 := Tropic.Step.cmp_link q5 q10 (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                              let q12 := Scale.R.val (Scale.res G q2)
                                              let q13 := q2 - q12
                                              let q14 := Tropic.Step.cost q5 q2
                                              let q15 := Tropic.Step.cost q5 q10
                                              let q16 := Scale.R.val (Scale.res G q10)
                                              let q17 := q10 - q16
                                              have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q19 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q6) fun h => q12)) (Tropic.fork q5 4
                                                                                 (Tropic.fork q5 3 (fun h => q14) fun h => q2) (Tropic.fork q5 5 (fun h => q8) fun h => q15))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                                Tropic.Step.cost q5 q16) fun h => q16) (Tropic.fork q5 9 (fun h => q10) fun h => Q 509000000)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q17) fun h => Q 510000000) (Tropic.fork q5 13
                                                (fun h => 2) fun h => Tropic.Op.sub q5 2 q2))) }
                                              have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl)
                                              have q21 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q20)
                                              let q23 := Tropic.Step.two q5
                                              have q26 := fun (q24 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                (Tropic.Step.of_zero q5 q8 true q24)
                                              have q27 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q20)
                                              have q30 := fun (q28 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
                                              have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q8 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                              have q35 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                              have q37 := fun (q22 : Tropic.Cmp q5 q23 q14 q6) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q22 q30
                                                (Tropic.Mag.rootMark q5 q23) :); have q32 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q31)
                                                (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 5 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.right _ _
                                                (@QS_cmp _)) q26 q32 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 5 q8 11 rfl rfl) q34 q11 _ q33 q35 :);
                                                (Tropic.Mag.finish _ _ q36 :)
                                              have q38 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q30 (Tropic.Mag.twoMark q5
                                                (Scale.v G))
                                              have q43 := Tropic.spot_intro q5 q19 10 (Q 509000000) 11 rfl rfl
                                              have q48 := Tropic.spot_intro q5 q19 12 (Q 510000000) 11 rfl rfl
                                              have q49 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                              have q50 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q49)
                                              have q51 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                                              have q52 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rightMark _ _ _ _ q51)
                                              have q53 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) 11 rfl rfl
                                              have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ q48 q50 q11 _ q52 q53
                                              have q56 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q20)
                                              have q59 := fun (q57 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
                                              have q64 := fun (q55 : Tropic.Cmp q5 q23 q15 q6) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q55 q59
                                                (Tropic.Mag.twoMark q5 q8) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q60)
                                                (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                (Tropic.Step.cmp_z _ _ _ _ q9) q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ q43 q9 q11 _ q62 (@Tropic.checked q5 q19 _ 11 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q63 :)
                                              have q65 := Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q64) q59
                                              have q66 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q65
                                                (@Tropic.Mag.leftMark q5 _ _ _ q51)
                                              have q69 := fun (q47 : ¬Tropic.Cmp q5 (Scale.v G) q10 q6) => have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _
                                                (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) q47 q11 _ q66 (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q67) :)
                                              have q70 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q69)
                                              have q71 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q17) (@Iff.refl _) q70
                                              have q73 := fun (q46 : Tropic.Cmp q5 q23 q10 q17) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 11 q17 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q71
                                                (Tropic.Step.cmp_link _ _ _ _ q46 q65) _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.plus q5 q19 _ _ q21 _ (@Tropic.Mag.scaleLB q5 q19 _ q10 _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl))) _
                                                (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q23 q15 _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl)
                                                (Tropic.Step.cost_ub _ _ q64) q59 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q19 _ q23 q10 _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) q17 _
                                                (Tropic.spot_intro q5 q19 11 q17 11 rfl rfl) q46 q65 (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
                                              have q74 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q19 11 q17 11 rfl rfl) q73
                                              have q78 := fun (q44 : ¬Tropic.Cmp q5 q23 q10 q16) => have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q19 8 q16 11 rfl rfl) q44 :);
                                                have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) q74 :);
                                                have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q10 _ (@Tropic.Lin.radd q5 q19 q17 _ (@Tropic.spot_intro q5 q19 11 q17 11 rfl rfl) q16 _
                                                (Tropic.spot_intro q5 q19 8 q16 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) (@Tropic.Op.subRow q5 q10 q16))) _ q75 :);
                                                (Tropic.Lin.finish q5 q19 false q10 true (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) q76 0 (@Tropic.checked q5 q19 _ 11 rfl rfl) q65 :)
                                              have q79 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q65
                                              have q80 := Tropic.spot_intro q5 q19 7 (Tropic.Step.cost q5 q16) 11 rfl rfl
                                              have q81 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 q16)
                                              have q82 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q19 8 q16 11 rfl rfl) _ _ q80 (Tropic.Step.cost_lb q5 q16) q79 q81
                                              have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q19 _ q16 _ (@Tropic.spot_intro q5 q19 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ q8 q16 (@Tropic.Mag.rootMark q5 _))) _ q82
                                              have q84 := Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q23 q15 _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) q10 _
                                                (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q64) q59 q81) _ (@Tropic.Mag.weak q5 q19 _ q23 q10 _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) q16 _
                                                (Tropic.spot_intro q5 q19 8 q16 11 rfl rfl) (Classical.byContradiction q78) q65 q81))
                                              have q85 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) _ q84 (@Tropic.checked q5 q19 _ 11 rfl rfl)
                                              have q86 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q85
                                              have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ q43 q9 q11 _ q86 (@Tropic.checked q5 q19 _ 11 rfl rfl)
                                              have q93 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.rscale q5 q19 _ _ (@Tropic.spot_intro q5 q19 13 _ 11 rfl rfl) q6 _
                                                (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 14 _ 11 rfl rfl) q2 _
                                                (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 13 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                              have q95 := Tropic.spot_intro q5 q19 14 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                                              have q96 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 503000000))
                                              have q99 := fun (q92 : ¬Tropic.Promo q5 true q6 q2) => have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) q92 :); have q97 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q95 q96) :);
                                                (Tropic.Lin.finish q5 q19 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                   (Tropic.Pack.spot (Nat.pow 11 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14))
                                                   (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 11 14))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q97) 1 (@Tropic.checked q5 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                              have q100 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99)
                                              have q105 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) (Tropic.Step.cost_lb q5 q2)
                                                (Tropic.Step.cmp_link _ q23 _ _ q100 q11) (Tropic.Mag.twoMark q5 (Scale.v G))
                                              have q112 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q13 _ (@Tropic.spot_intro q5 q19 0 q13 11 rfl rfl) q12 _
                                                (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q12)))
                                              have q120 := fun (q1 : ¬Grow (peak G) (aim G) 1) => have q40 := (fun (q39 : Tropic.Cmp q5 q16 q12 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q39) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@Scale.R.mod G (Scale.res G q2)) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q5
                                                (Scale.v G)) :); have q91 := (fun (q42 : Tropic.Cmp q5 q23 q12 q2) => have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q19 _ q8 q2 _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) q6 _
                                                (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q23 q12 q2 q42 (Tropic.Step.cmp_z _ _ _ _ q40)) (@Tropic.Mag.leftMark q5 _ q8 q16
                                                (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.weak q5 q19 _ q23 q12 _ (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) q42
                                                (Tropic.Step.cmp_z _ _ _ _ q40) q81) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q40 q11 _ q88
                                                (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q89) :) :); have q101 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                                                (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q91 (Tropic.Step.cmp_link _ q23 _ _ q100 q11) :); have q102 := (Tropic.Mag.plus _ _ _ _
                                                (Tropic.Mag.plus _ _ _ _ q21 _ q38) _ (Tropic.Mag.plus _ _ _ _ q41 _ q101) :); have q103 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ q102
                                                (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q104 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) q103 :); have q106 := (Tropic.Mag.plus _ _ _ _
                                                (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q104 _ q105) :); have q108 := (fun (q3 : ¬Tropic.Cmp q5
                                                (Scale.v G) q2 q6) => have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) q3 q11 _ q106
                                                (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q108) :);
                                                have q110 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q109 :); have q113 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) q91 :);
                                                have q117 := (fun (q111 : ¬Tropic.Cmp q5 q23 q12 q13) => have q114 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q19 0 q13 11 rfl rfl) q111 :);
                                                have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q113 (Tropic.Pack.spot (Nat.pow 11 0)) q114 :); (Tropic.Lin.finish q5 q19 false q12 true
                                                (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot
                                                (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q115) 0 (@Tropic.checked q5 q19 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q40) :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q40) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                                (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q110 q118 _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.strong q5 q19 _ q16 q6 _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q12 _
                                                (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q40 q11) _ (@Tropic.Mag.weak q5 q19 _ q23 q12 _ (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q19 0 q13 11 rfl rfl)
                                                (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :)
                                              exact Classical.byContradiction q120))).bend (soft 0)
  have op : O.energy = G.res (htail (blur f g v 0) a ^2) :=
    hot_zero a _ m (w.soft _)
  have mo : O.Mild (aim G) := Ray.Mild.zero.bend (soft 0)
  have energy : (F n).energy =ₐ[aim G] O.energy := by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 qi2 qi3
                                                       have q3 := @Scale.instIsStrictOrderedRingR G
                                                       let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                       let q5 := Tropic.Step.two q4
                                                       let q6 := Ray.energy (F n) - Ray.energy O
                                                       have q7 := Tropic.Op.subRow q4 (Ray.energy (F n)) (Ray.energy (F 0))
                                                       have q8 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.energy O - Ray.energy (F 0)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                            fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ray.energy O) fun h => Ray.energy (F n)) (Tropic.fork q4 5 (fun h => Ray.energy
                                                         (F n) - Ray.energy (F 0)) fun h => Ray.energy (F 0))) }) 5 (Ray.energy (F n) - Ray.energy (F 0)) 13 rfl rfl
                                                       have q9 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.energy O - Ray.energy (F 0)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                            fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ray.energy O) fun h => Ray.energy (F n)) (Tropic.fork q4 5 (fun h => Ray.energy
                                                         (F n) - Ray.energy (F 0)) fun h => Ray.energy (F 0))) }) 6 (Ray.energy (F 0)) 13 rfl rfl
                                                       have q10 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.energy O - Ray.energy (F 0)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                             fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ray.energy O) fun h => Ray.energy (F n)) (Tropic.fork q4 5 (fun h => Ray.energy
                                                         (F n) - Ray.energy (F 0)) fun h => Ray.energy (F 0))) }) 4 (Ray.energy (F n)) 13 rfl rfl
                                                       have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 13 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                       have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7) _ q11
                                                       have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _
                                                         (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q12
                                                       have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.res G (Scale.v accuracy)) (Tropic.Step.one q4) (Ray.energy O - Ray.energy (F 0))) (@Iff.refl _) (Ray.Near.energy oz mo)
                                                       have q19 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.energy O - Ray.energy (F 0)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                             fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ray.energy O) fun h => Ray.energy (F n)) (Tropic.fork q4 5 (fun h => Ray.energy
                                                         (F n) - Ray.energy (F 0)) fun h => Ray.energy (F 0))) }) 1 (Tropic.Step.one q4) 13 rfl rfl
                                                       have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.res G (Scale.v accuracy)) (Tropic.Step.one q4) (Ray.energy (F n) - Ray.energy (F 0))) (@Iff.refl _) bridge
                                                       have q22 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.energy O - Ray.energy (F 0)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                          fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ray.energy O) fun h => Ray.energy (F n)) (Tropic.fork q4 5 (fun h => Ray.energy
                                                         (F n) - Ray.energy (F 0)) fun h => Ray.energy (F 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                       have q25 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.energy O - Ray.energy (F 0)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                             fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ray.energy O) fun h => Ray.energy (F n)) (Tropic.fork q4 5 (fun h => Ray.energy
                                                         (F n) - Ray.energy (F 0)) fun h => Ray.energy (F 0))) }) 0 (Ray.energy O - Ray.energy (F 0)) 13 rfl rfl
                                                       have q27 := Tropic.Lin.ofZero _ _ false q6 _ q13
                                                       have q32 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.energy O - Ray.energy (F 0)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                          fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ray.energy O) fun h => Ray.energy (F n)) (Tropic.fork q4 5 (fun h => Ray.energy
                                                         (F n) - Ray.energy (F 0)) fun h => Ray.energy (F 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                       have q34 := fun (q1 : ¬AlmostEq (aim G) (Ray.energy (F n)) (Ray.energy O)) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 (Scale.res G (Scale.v accuracy)) (Tropic.Step.one q4) q6) => q1
                                                         (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) :); have q24 := (fun
                                                         (q14 : Tropic.Cmp q4 q5 q6 (Ray.energy (F n) - Ray.energy (F 0))) => have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q19 q6 _
                                                         (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _
                                                         (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ q8 q14 q18 (@Tropic.Mag.twoMark q4 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q19 q20
                                                         (Tropic.Step.cmp_link _ _ _ _ q14 q18) _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q29 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (Ray.energy O - Ray.energy (F 0))) =>
                                                         have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q8 q24) (Tropic.Pack.spot (Nat.pow 13 0))
                                                         (Tropic.Lin.ofSmall _ _ false _ false _ _ q25 q2) :); (Tropic.Lin.finish q4
                                                         ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Ray.energy O - Ray.energy (F 0)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                                                         (Tropic.fork q4 3 (fun h => Ray.energy O) fun h => Ray.energy (F n)) (Tropic.fork q4 5 (fun h => Ray.energy (F n) - Ray.energy (F 0)) fun h => Ray.energy (F 0))) }) false q6 true
                                                         (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                         (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q26) 0 (@Tropic.checked q4 _ _ 13 rfl rfl) q18 :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q29) q18 :); have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q19 q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl)
                                                         (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ q25
                                                         (Classical.byContradiction q29) q18 (@Tropic.Mag.twoMark q4 _)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q19 q17 q30 _ q31 q32 :); (Tropic.Mag.finish _ _ q33 :)
                                                       exact Classical.byContradiction q34)
  have mn : (F n).Mild (aim G) := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2 qi3
                                      have q2 := @Scale.instIsStrictOrderedRingR G
                                      let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                      let q4 := Tropic.Step.one q3
                                      let q5 := Ray.energy (F n)
                                      have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.res G (Scale.v accuracy)) q4 (q5 - Ray.energy O)) (@Iff.refl _) energy
                                      let q9 := Tropic.Step.two q3
                                      have q11 := Tropic.Mag.rootMark q3 (Scale.res G (Scale.v accuracy))
                                      have q12 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q5) (Tropic.fork q3 2 (fun h => q5 - Ray.energy O) fun h => Ray.energy O) }) 3
                                        (Ray.energy O) 7 rfl rfl
                                      have q13 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q5) (Tropic.fork q3 2 (fun h => q5 - Ray.energy O) fun h =>
                                        Ray.energy O) }) 0 q4 7 rfl rfl
                                      have q15 := Tropic.Mag.twoMark q3 (Scale.res G (Scale.v accuracy))
                                      have q19 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q5) (Tropic.fork q3 2 (fun h => q5 - Ray.energy O) fun h => Ray.energy O) }) 2
                                        (q5 - Ray.energy O) 7 rfl rfl
                                      have q31 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q5) (Tropic.fork q3 2 (fun h => q5 - Ray.energy O) fun h =>
                                        Ray.energy O) }) 1 q5 7 rfl rfl
                                      have q32 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q5) (Tropic.fork q3 2 (fun h => q5 - Ray.energy O) fun h => Ray.energy O) })
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q34 := fun (q1 : ¬Ray.Mild (aim G) (F n)) => have q10 := (Tropic.Step.cmp_z q3 (Scale.res G (Scale.v accuracy)) q5 q4 q1 :); have q18 := (fun (q8 : Tropic.Cmp q3 q9 q5 (Ray.energy O)) =>
                                        have q14 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 mo (Tropic.Step.cmp_link _ _ _ _ q8 q10) q11 :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (@Tropic.spot_intro q3 _ 1 q5 7 rfl rfl) _ _ q12 q8 q10 q15 :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 q5 7 rfl rfl) q1
                                        (Tropic.Step.cmp_z _ _ _ _ q6) _ (Tropic.Mag.plus _ _ _ _ q14 _ q16) (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :) :); have q25 := (fun (q22 : Tropic.Good q3 true true q5) =>
                                        have q23 := (Tropic.Step.sign_zero q3 q5 (@Ray.energy_nonneg G κ C (room Ω pos) (F n)) q22 :); (Tropic.Step.cmp_z q3 (Scale.res G (Scale.v accuracy)) q5 q4 q1 q23 :) :); have q27 := (fun
                                        (q7 : ¬Tropic.Promo q3 true q5 (q5 - Ray.energy O)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q18)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q7) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 _ _ q5 _ (@Tropic.Lin.radd q3 _ _ _
                                        (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q3 _ 1 q5 7 rfl rfl) (@Tropic.Op.subRow q3 q5 _))) _ q20 :); (Tropic.Lin.finish q3
                                        ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q5) (Tropic.fork q3 2 (fun h => q5 - Ray.energy O) fun h => Ray.energy O) }) true q5 true (Tropic.Pack.spot
                                        (Nat.pow 7 1)) (@Tropic.spot_intro q3 _ 1 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q21 0
                                        (@Tropic.checked q3 _ _ 7 rfl rfl) q25 :) :); have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q29 := (Tropic.Mag.strong _ _ (Scale.res G
                                        (Scale.v accuracy)) _ _ _ q19 _ _ q13 q6 (Tropic.Step.cmp_link _ q9 _ _ q28 q10) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q3 _ _ q9 q5 _
                                        (@Tropic.spot_intro q3 _ 1 q5 7 rfl rfl) _ _ q19 q28 q10 q15) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q31 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q30 q32 :); (Tropic.Mag.finish _ _ q33 :)
                                      exact Classical.byContradiction q34)
  have close : F n ≈ᵣ[aim G] (d.line g v b N).bend (hot G a 0 m (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                     have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                     have q6 := fun (q1 : ¬Scale.Mod accuracy 0) => Tropic.Step.cmp_z q3 (Scale.v accuracy) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                                     exact Classical.byContradiction q6))) :=
    (((l.plays.finish _ _ _ w.le w.short).symm.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 _ _ _
                                                         let q2 := Scale.v accuracy
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         let q6 := Tropic.Step.one q5
                                                         have q7 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
                                                         let q8 := Q 503000000
                                                         have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
                                                         let q10 := Scale.v polish
                                                         have q11 := Tropic.Step.cmp_link q5 q10 (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                         let q12 := Scale.R.val (Scale.res G q2)
                                                         let q13 := q2 - q12
                                                         let q14 := Tropic.Step.cost q5 q2
                                                         let q15 := Tropic.Step.cost q5 q10
                                                         let q16 := Scale.R.val (Scale.res G q10)
                                                         let q17 := q10 - q16
                                                         have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q19 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q6) fun h => q12))
                                                                                            (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q14) fun h => q2) (Tropic.fork q5 5 (fun h => q8) fun h => q15))) (Tropic.fork q5 10 (Tropic.fork q5 8
                                                           (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q16) fun h => q16) (Tropic.fork q5 9 (fun h => q10) fun h => Q 509000000)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q17)
                                                           fun h => Q 510000000) (Tropic.fork q5 13 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2))) }
                                                         have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl)
                                                         have q21 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q20)
                                                         let q23 := Tropic.Step.two q5
                                                         have q26 := fun (q24 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                           (Tropic.Step.of_zero q5 q8 true q24)
                                                         have q27 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q20)
                                                         have q30 := fun (q28 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
                                                         have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q8 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                         have q35 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                                         have q37 := fun (q22 : Tropic.Cmp q5 q23 q14 q6) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q22 q30 (Tropic.Mag.rootMark q5 q23) :); have q32 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) _
                                                           (Tropic.Mag.plus _ _ _ _ q27 _ q31) (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 5 q8 11 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) q26 q32 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q19 5 q8 11 rfl rfl) q34 q11 _ q33 q35 :); (Tropic.Mag.finish _ _ q36 :)
                                                         have q38 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q30
                                                           (Tropic.Mag.twoMark q5 (Scale.v G))
                                                         have q43 := Tropic.spot_intro q5 q19 10 (Q 509000000) 11 rfl rfl
                                                         have q48 := Tropic.spot_intro q5 q19 12 (Q 510000000) 11 rfl rfl
                                                         have q49 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                         have q50 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q49)
                                                         have q51 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                                                         have q52 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rightMark _ _ _ _ q51)
                                                         have q53 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) 11 rfl rfl
                                                         have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ q48 q50 q11 _ q52 q53
                                                         have q56 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q20)
                                                         have q59 := fun (q57 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
                                                         have q64 := fun (q55 : Tropic.Cmp q5 q23 q15 q6) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q55 q59 (Tropic.Mag.twoMark q5 q8) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) _
                                                           (Tropic.Mag.plus _ _ _ _ q56 _ q60) (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl)
                                                           (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ q43 q9 q11 _ q62
                                                           (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                                                         have q65 := Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q64) q59
                                                         have q66 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q65
                                                           (@Tropic.Mag.leftMark q5 _ _ _ q51)
                                                         have q69 := fun (q47 : ¬Tropic.Cmp q5 (Scale.v G) q10 q6) => have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) q47 q11 _ q66 (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q67) :)
                                                         have q70 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q69)
                                                         have q71 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q17) (@Iff.refl _) q70
                                                         have q73 := fun (q46 : Tropic.Cmp q5 q23 q10 q17) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 11 q17 11 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q71 (Tropic.Step.cmp_link _ _ _ _ q46 q65) _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.plus q5 q19 _ _ q21 _
                                                           (@Tropic.Mag.scaleLB q5 q19 _ q10 _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl))) _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q23 q15 _
                                                           (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q64) q59 (Tropic.Mag.twoMark q5 (Scale.v G))) _
                                                           (@Tropic.Mag.weak q5 q19 _ q23 q10 _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) q17 _ (Tropic.spot_intro q5 q19 11 q17 11 rfl rfl) q46 q65 (Tropic.Mag.twoMark q5 (Scale.v G)))))
                                                           (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
                                                         have q74 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q19 11 q17 11 rfl rfl) q73
                                                         have q78 := fun (q44 : ¬Tropic.Cmp q5 q23 q10 q16) => have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q19 8 q16 11 rfl rfl) q44 :);
                                                           have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) q74 :);
                                                           have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q10 _ (@Tropic.Lin.radd q5 q19 q17 _ (@Tropic.spot_intro q5 q19 11 q17 11 rfl rfl) q16 _
                                                           (Tropic.spot_intro q5 q19 8 q16 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) (@Tropic.Op.subRow q5 q10 q16))) _ q75 :);
                                                           (Tropic.Lin.finish q5 q19 false q10 true (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) q76 0 (@Tropic.checked q5 q19 _ 11 rfl rfl) q65 :)
                                                         have q79 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q65
                                                         have q80 := Tropic.spot_intro q5 q19 7 (Tropic.Step.cost q5 q16) 11 rfl rfl
                                                         have q81 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 q16)
                                                         have q82 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q19 8 q16 11 rfl rfl) _ _ q80 (Tropic.Step.cost_lb q5 q16) q79 q81
                                                         have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q19 _ q16 _ (@Tropic.spot_intro q5 q19 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ q8 q16
                                                           (@Tropic.Mag.rootMark q5 _))) _ q82
                                                         have q84 := Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q23 q15 _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) q10 _
                                                           (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q64) q59 q81) _ (@Tropic.Mag.weak q5 q19 _ q23 q10 _ (Tropic.spot_intro q5 q19 9 q10 11 rfl rfl) q16 _
                                                           (Tropic.spot_intro q5 q19 8 q16 11 rfl rfl) (Classical.byContradiction q78) q65 q81))
                                                         have q85 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 6 q15 11 rfl rfl) _ q84 (@Tropic.checked q5 q19 _ 11 rfl rfl)
                                                         have q86 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q85
                                                         have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ q43 q9 q11 _ q86 (@Tropic.checked q5 q19 _ 11 rfl rfl)
                                                         have q93 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.rscale q5 q19 _ _ (@Tropic.spot_intro q5 q19 13 _ 11 rfl rfl) q6 _
                                                           (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 14 _ 11 rfl rfl) q2 _
                                                           (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 13 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                         have q95 := Tropic.spot_intro q5 q19 14 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                                                         have q96 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 503000000))
                                                         have q99 := fun (q92 : ¬Tropic.Promo q5 true q6 q2) => have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) q92 :);
                                                           have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14)))
                                                           (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q95 q96) :); (Tropic.Lin.finish q5 q19 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                             (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q97) 1
                                                                                                             (@Tropic.checked q5 q19 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                         have q100 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99)
                                                         have q105 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) (Tropic.Step.cost_lb q5 q2)
                                                           (Tropic.Step.cmp_link _ q23 _ _ q100 q11) (Tropic.Mag.twoMark q5 (Scale.v G))
                                                         have q112 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q13 _ (@Tropic.spot_intro q5 q19 0 q13 11 rfl rfl) q12 _
                                                           (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q12)))
                                                         have q120 := fun (q1 : ¬Grow (peak G) (aim G) 1) => have q40 := (fun (q39 : Tropic.Cmp q5 q16 q12 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q39) :);
                                                           have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@Scale.R.mod G (Scale.res G q2))
                                                           (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q91 := (fun (q42 : Tropic.Cmp q5 q23 q12 q2) => have q88 := (Tropic.Mag.plus _ _ _ _
                                                           (@Tropic.Mag.weak q5 q19 _ q8 q2 _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                           (@Tropic.Step.cmp_link q5 q23 q12 q2 q42 (Tropic.Step.cmp_z _ _ _ _ q40)) (@Tropic.Mag.leftMark q5 _ q8 q16 (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.weak q5 q19 _ q23 q12 _
                                                           (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) q42 (Tropic.Step.cmp_z _ _ _ _ q40) q81) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q40 q11 _ q88 (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                           (Tropic.Mag.joinOut _ _ _ _ q87 q89) :) :); have q101 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) _ _
                                                           (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q91 (Tropic.Step.cmp_link _ q23 _ _ q100 q11) :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q38) _
                                                           (Tropic.Mag.plus _ _ _ _ q41 _ q101) :); have q103 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ q102 (@Tropic.checked q5 q19 _ 11 rfl rfl) :);
                                                           have q104 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q14 11 rfl rfl) q103 :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _
                                                           (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q104 _ q105) :); have q108 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
                                                           have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) q3 q11 _ q106
                                                           (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q108) :);
                                                           have q110 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q109 :); have q113 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                           (Tropic.spot_intro q5 q19 4 q2 11 rfl rfl) q91 :); have q117 := (fun (q111 : ¬Tropic.Cmp q5 q23 q12 q13) => have q114 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                           (Tropic.spot_intro q5 q19 0 q13 11 rfl rfl) q111 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q113 (Tropic.Pack.spot
                                                           (Nat.pow 11 0)) q114 :); (Tropic.Lin.finish q5 q19 false q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q115) 0 (@Tropic.checked q5 q19 _ 11 rfl rfl)
                                                           (Tropic.Step.cmp_z _ _ _ _ q40) :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q40) :);
                                                           have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q110 q118 _ (@Tropic.Mag.plus q5 q19 _ _
                                                           (@Tropic.Mag.strong q5 q19 _ q16 q6 _ (Tropic.spot_intro q5 q19 1 q6 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q40 q11) _ (@Tropic.Mag.weak q5 q19 _ q23 q12 _
                                                           (Tropic.spot_intro q5 q19 2 q12 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q19 0 q13 11 rfl rfl) (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q5
                                                           (Scale.v G)))) (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :)
                                                         exact Classical.byContradiction q120))).bend (soft n)).trans
      (fade a _ m (w.soft n) (by rw [w.last]; (set_option backward.isDefEq.respectTransparency false in
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                               let q5 := Q 503000000
                                               have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                                 (Tropic.Step.of_zero q4 q5 true q2)
                                               let q8 := Tropic.Step.one q4
                                               have q9 := Tropic.Step.cmp_link q4 (Scale.v accuracy) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                               let q10 := Tropic.Step.cost q4 (Scale.v accuracy)
                                               have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v accuracy)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Q 503500000) fun h => δ⁻¹) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 1 q8 11 rfl rfl
                                               have q13 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.ofOne _ _ _ q12)
                                               have q14 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
                                               have q15 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 503500000) q8) (@Iff.refl _) (Q_gap q14)
                                               have q16 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v accuracy)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Q 503500000) fun h => δ⁻¹) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 3 (Q 503500000) 11 rfl rfl
                                               have q17 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v accuracy)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Q 503500000) fun h => δ⁻¹) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 4 (δ⁻¹) 11 rfl rfl
                                               have q18 := Tropic.Mag.ofInv _ _ _ _ q16 _ _ q17 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (δ⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                               have q19 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q18)
                                               let q23 := Tropic.Step.two q4
                                               have q26 := fun (q24 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q24)
                                               have q33 := @Iff.mp _ (¬Tropic.Cmp q4 q23 (Q 503500000) q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                               have q34 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v accuracy)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Q 503500000) fun h => δ⁻¹) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v accuracy))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 11 1))))))) 11 rfl rfl
                                               have q37 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v accuracy)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Q 503500000) fun h => δ⁻¹) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 0 q10 11 rfl rfl
                                               have q38 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v accuracy)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Q 503500000) fun h => δ⁻¹) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 2 (Scale.v accuracy) 11 rfl rfl
                                               have q41 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q8 _ q12 1 2 (@Tropic.Op.castRow q4 2)) _
                                                 (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                               have q42 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v accuracy)) (Tropic.fork q4 4
                                                 (Tropic.fork q4 3 (fun h => Q 503500000) fun h => δ⁻¹) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v accuracy))) }) 6 (Tropic.Op.sub q4 2 (Scale.v accuracy)) 11 rfl rfl
                                               have q43 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v accuracy))) (Tropic.Op.leSub q4 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
                                               have q46 := fun (q40 : ¬Tropic.Promo q4 true q8 (Scale.v accuracy)) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q42 q43) :);
                                                 (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v accuracy)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                                    (fun h => Q 503500000) fun h => δ⁻¹) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v accuracy))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q12 (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 1 (@Tropic.checked q4 _ _ 11 rfl rfl)
                                                    (Tropic.Step.pos_one q4) :)
                                               have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                                               have q48 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q12 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q23 _ _ q47 q9) (Tropic.Mag.rootMark q4 q5)
                                               have q54 := fun (q1 : ¬Scale.Tiny accuracy δ⁻¹) => have q21 := (fun (q20 : ¬Tropic.Cmp q4 (Scale.v accuracy) q8 δ⁻¹) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q36 := (fun
                                                 (q22 : Tropic.Cmp q4 q23 q10 q8) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ _ q12 q22 q26 (Tropic.Mag.rootMark q4 q23) :);
                                                 have q28 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q23 _ (@Tropic.Mag.negUnit q4 _ _ (Tropic.Mag.ofOne _ _ _ q12))) _ q27 :); have q29 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ q28 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q17 (Classical.byContradiction q21) q9 q29 :);
                                                 have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q23 _ (Tropic.Mag.negUnit _ _ _ q18)) _ q30 :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q23 _
                                                 (@Tropic.Mag.ofUnit q4 _ q23 _ (Tropic.Mag.ofOne _ _ _ q12)) 2) _ q31 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q16 q33 q9 _ q32 q34 :); (Tropic.Mag.finish _ _ q35 :) :);
                                                 have q39 := (Tropic.Mag.weak _ _ _ q23 _ _ q37 _ _ q38 (Tropic.Step.cost_ub _ _ q36) q26 (Tropic.Mag.twoMark q4 q5) :); have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q5 _
                                                 (@Tropic.Mag.negUnit q4 _ _ (Tropic.Mag.ofOne _ _ _ q12))) _ (Tropic.Mag.plus _ _ _ _ q39 _ q48) :); have q50 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ q49 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q17 (Classical.byContradiction q21) q9 q50 :);
                                                 have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q13 2) _ (Tropic.Mag.plus _ _ _ _ q19 _ q51) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q16 q15 q9 _ q52 q34 :);
                                                 (Tropic.Mag.finish _ _ q53 :)
                                               exact Classical.byContradiction q54)) _)
  have close_sq := close.energy mn
  rw [off] at close_sq
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Scale.v accuracy
   let q3 := Scale.R.val (Ray.tail2 (line d g v b N) 0 (Scale.res G a))
   let q4 := htail sd a
   let q5 := q4 ^ 2
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Q 503000000
   let q10 := Tropic.Step.zero q8
   have q12 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q9 true q6)
   let q13 := Tropic.Step.one q8
   have q14 := Tropic.Step.cmp_link q8 q2 q9 q13 (@And.right _ _ (@QS_cmp _)) q12
   let q15 := blur f g v 0
   let q16 := q15 - sd
   let q17 := q3 - q5
   let q18 := htail q15 a
   let q19 := q18 ^ 2
   let q20 := |q15 - sd|
   let q21 := Tropic.Op.sub q8 q20 q16
   let q22 := q18 - q4
   let q23 := |q22|
   let q24 := Tropic.Op.sub q8 q23 q22
   let q25 := Tropic.Op.mul q8 q4 q24
   let q26 := Tropic.Op.neg q8 q22
   let q27 := Tropic.Op.sub q8 q23 q26
   let q28 := Tropic.Op.mul q8 q4 q27
   let q29 := Tropic.Op.mul q8 q18 q24
   let q30 := Tropic.Step.cost q8 q2
   let q31 := Scale.R.val (Scale.res G q2)
   let q32 := Scale.R.val (Ray.energy (F n))
   let q33 := Scale.R.val (Ray.energy O)
   let q34 := q32 - q33
   let q35 := q2 - q31
   let q36 := q32 - q3
   let q37 := Scale.R.val (Scale.res G q19)
   let q38 := q19 - q37
   let q39 := Tropic.Op.sub q8 |sd| sd
   let q40 := Tropic.Op.sub q8 |a| a
   let q41 := Tropic.Op.mul q8 q18 q27
   let q42 : (Tropic.Basis q8) := { base := 33, env := Tropic.fork q8 14 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q13) (Tropic.fork q8 1 (fun h => q9) fun h => q16)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q17)
                                      fun h => q18) (Tropic.fork q8 5 (fun h => q19) fun h => q21))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => q4) fun h => q5) (Tropic.fork q8 9 (fun h => q24) fun h => a))
                                      (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q25) fun h => q27) (Tropic.fork q8 13 (fun h => q28) fun h => q29)))) (Tropic.fork q8 21 (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => q30)
     (Tropic.fork q8 16 (fun h => q2) fun h => Tropic.Step.cost q8 q31)) (Tropic.fork q8 19 (Tropic.fork q8 18 (fun h => q31) fun h => q34) (Tropic.fork q8 20 (fun h => Tropic.Step.cost q8 q9) fun h => Q 510000000))) (Tropic.fork q8 25
     (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => q35) fun h => q36) (Tropic.fork q8 24 (fun h => q38) fun h => sd)) (Tropic.fork q8 27 (Tropic.fork q8 26 (fun h => q39) fun h => q40) (Tropic.fork q8 28 (fun h => q41) fun h => q3)))) }
   let q43 := Tropic.Step.two q8
   have q44 := @Iff.mp _ (¬Tropic.Cmp q8 q43 q9 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@And.right _ _ (@QS_cmp _)) q12 (@Tropic.Mag.rightMark q8 _ q43 q2 (@Tropic.Mag.rootMark q8 _))
   have q46 := Tropic.checked q8 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 1))))) 33 rfl rfl
   have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 1 q9 33 rfl rfl) q44 q14 _ q45 q46
   have q53 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q54 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q4 _ _ _ 1 1 q53
   have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q56 := Tropic.X.NF.mul _ q4 q4 q5 _ _ _ (Tropic.Op.powTwo q8 q4) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q4) q55
   have q58 := Tropic.spot_intro q8 q42 20 (Tropic.Step.cost q8 q9) 33 rfl rfl
   let q59 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q43 q9) (Scale.v G)
   have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q59)
   have q61 := Tropic.Mag.marked _ _ _ _ _ q58 (Tropic.Mag.rightMark _ _ _ _ q60)
   have q62 := Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.weak q8 q42 q59 q43 q9 _ (Tropic.spot_intro q8 q42 1 q9 33 rfl rfl) _ _ q58 (@Tropic.Step.cost_lb q8 q9) q12 (@Tropic.Mag.leftMark q8 q59 q43 q9 q60))
   have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 _ _ (@Tropic.Mag.ofOne q8 q42 _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl))) _ q62
   have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 1 q9 33 rfl rfl) q44 q14 _ q63 (@Tropic.checked q8 q42 _ 33 rfl rfl)
   have q65 := Tropic.spot_intro q8 q42 21 (Q 510000000) 33 rfl rfl
   have q66 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 510000000 rfl
   have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Q 510000000) q13) (@Iff.refl _) (Q_gap q66)
   have q68 := Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.rightMark q8 q59 _ _ (Tropic.Mag.rootMark q8 q59))
   have q69 := Tropic.checked q8 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 21))))) 33 rfl rfl
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ q65 q67 q14 _ q68 q69
   have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl)
   have q73 := Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q72)
   have q85 := Tropic.Mag.ofUnit _ _ q43 _ (Tropic.Mag.negUnit _ _ _ q72)
   have q88 := fun (q86 : Tropic.Good q8 false false q30) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q86)
   have q93 := fun (q84 : Tropic.Cmp q8 q43 q30 q13) => have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q84 q88 (Tropic.Mag.rootMark q8 q43) :);
     have q90 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q85 _ q89) (@Tropic.checked q8 q42 _ 33 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@And.right _ _ (@QS_cmp _)) q12 q90 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 1 q9 33 rfl rfl) q44 q14 _ q91 q46 :); (Tropic.Mag.finish _ _ q92 :)
   have q94 := Tropic.Mag.weak q8 q42 q59 q43 q30 (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q8 q42 16 q2 33 rfl rfl)
     (Tropic.Step.cost_ub _ _ q93) q88 (Tropic.Mag.leftMark _ _ _ _ q60)
   have q95 := Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.cost_ub _ _ q93) q88
   have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 16 q2 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@And.left _ _ (@QS_cmp _)) q95 (Tropic.Mag.rightMark _ _ _ _ q60)
   have q97 := Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q94 _ q96)
   have q98 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl) _ q97 (@Tropic.checked q8 q42 _ 33 rfl rfl)
   let q109 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) a (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q109
   have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q121 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) sd (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q122 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q121
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q125 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q109
   let q126 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q121
   have q127 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q125 q126
   let q131 := Tropic.Op.neg q8 sd
   have q133 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q121
   have q134 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q133 rfl
   have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q136 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 sd) rfl (Tropic.X.NF.atom q8 sd) q135
   let q137 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|sd|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q138 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q137
   have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q138
   have q140 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q124 q139
   have q141 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (|sd|) q131) (Tropic.X.NF.atom q8 (|sd|)) q136 q140
   let q143 := Tropic.Op.sub q8 |sd| q131
   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q145 q124 q146
   have q149 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q121 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q150 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q137) q122
   have q151 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q149 q150
   have q153 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q154 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q153 q124 q146
   have q155 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q135 q139
   have q156 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (|sd|) sd) (Tropic.X.NF.atom q8 (|sd|)) (Tropic.X.NF.atom q8 sd) q155
   have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q145 q135 q146
   have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q171 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (|a|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q172 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q171
   have q173 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q172
   have q174 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q170 q173
   have q175 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (|a|) a) (Tropic.X.NF.atom q8 (|a|)) (Tropic.X.NF.atom q8 a) q174
   have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q170 q176 q146
   let q179 := |sd| + |a|
   have q180 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q138 q172
   have q181 := Tropic.X.NF.add q8 (|sd|) (|a|) q179 q138 q172 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q138 q172) rfl (Tropic.X.NF.atom q8 (|sd|)) (Tropic.X.NF.atom q8 (|a|)) q180
   have q182 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q183 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q184 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q183
   have q185 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q184
   have q186 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q182 q185
   have q187 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q153 q186 q185
   have q188 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q179) (Tropic.X.NF.atom q8 q4) q181 q187
   have q189 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q4 q179)) (Tropic.Op.leSub q8 q4 q179) (And.right (htail_bounds sd a))
   have q190 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q191 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q182 q190 q146
   have q192 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q153 q191 q146
   have q193 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q188 q189) q192
   have q194 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q110 q138
   let q195 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q183
   have q196 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q195
   have q197 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q182 q196
   have q198 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q138 q110) q195
   have q199 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q194 q197 q198
   have q200 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q110
   have q201 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q153 q200
   have q202 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q122 q195
   let q203 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q195 q122
   have q204 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q110 q203
   have q205 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q201 q202 q204
   have q207 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q195
   have q208 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q195 q122 q126 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q195 q135 q207
   have q209 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q125 q126 q110 q203 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q195 q195 q170 q208 q196
   have q211 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q213 := Tropic.Op.mul q8 q4 q18
   have q215 := Tropic.Step.prod_sign q8 q4 q18 q213 rfl false false (And.left (htail_bounds sd a)) (And.left (htail_bounds q15 a))
   let q218 := Tropic.Op.neg q8 a
   have q220 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q109
   have q221 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q220 rfl
   have q222 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 a) rfl (Tropic.X.NF.atom q8 a) q170
   have q223 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q112 q173
   have q224 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (|a|) q218) (Tropic.X.NF.atom q8 (|a|)) q222 q223
   let q226 := Tropic.Op.sub q8 |a| q218
   have q228 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q112 q176 q146
   have q230 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q109 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q231 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q110 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q171)
   have q232 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q230 q231
   have q234 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q112 q182 q146
   let q255 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q256 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q255
   have q257 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q256
   have q258 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q135 q257
   have q259 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q15 sd) (Tropic.X.NF.atom q8 q15) (Tropic.X.NF.atom q8 sd) q258
   let q260 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 q126
   have q261 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q262 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q261 q135 q146
   let q264 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q265 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q264
   have q266 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q265
   have q267 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q211 q266
   have q268 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q18 q4) (Tropic.X.NF.atom q8 q18) (Tropic.X.NF.atom q8 q4) q267
   have q269 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q264 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q270 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q271 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q270
   have q272 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q271
   have q273 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q269 q272
   have q274 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q271
   have q275 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q273 q190 q274
   have q276 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q23 q22) (Tropic.X.NF.atom q8 q23) q268 q275
   have q277 := Tropic.X.D.good _ true q18 false _ _ q276 (Tropic.Op.maxX q8 q22 q26)
   have q278 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q122 q184
   let q279 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q255
   have q280 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q279 q271
   let q281 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q264
   let q282 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q271 q279
   have q283 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q281 q282
   have q284 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q280 q283
   let q285 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q282
   have q286 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q285 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q184 q122)
   have q287 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q284 q278 q286
   have q288 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q122
   have q289 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q211 q288
   have q290 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q285 q122
   have q291 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q285 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q184 q122) q195 q122 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q285 q122) q289 q290
   have q293 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q294 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q295 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q294
   have q296 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q295
   have q297 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q124 q296
   have q298 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q295
   have q299 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q293 q297 q298
   have q300 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q20 q16) (Tropic.X.NF.atom q8 q20) q259 q299
   have q301 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q294 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q302 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q294
   have q303 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q295 q122 q302 q126 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q301 q124 q146
   have q304 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q293 q303 q146
   let q307 := a - a
   let q308 := |q307|
   let q309 := Tropic.Op.sub q8 q308 q307
   let q311 := Tropic.Op.neg q8 q307
   have q312 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 a a) (Tropic.X.NF.atom q8 a) (Tropic.X.NF.atom q8 a) q200
   have q313 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q307) rfl q312 q146
   let q314 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q308 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q315 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q314
   have q316 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q315
   have q317 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q308 q311) (Tropic.X.NF.atom q8 q308) q313 q316
   have q318 := Tropic.X.D.good _ true q309 false _ _ q317 (Tropic.Op.maxY q8 q307 q311)
   have q319 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q308 q307) (Tropic.X.NF.atom q8 q308) q312 q316
   have q320 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q314 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q322 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q314 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q324 := fun (q310 : ¬Tropic.Good q8 false false q309) => have q321 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q8 _ q309 _ _ q315 q317 (@Tropic.Step.of_zero q8 _ _ (@Tropic.Op.maxComp q8 q307 q311 q310))) q320 :);
     have q323 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q318 q319) (Tropic.X.D.doneNeg _ _ _ _ _ q321 q319 q322) :); (q310 q323 :)
   let q328 := q20 + q308
   have q329 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q295 q315
   have q330 := Tropic.X.NF.add q8 q20 q308 q328 q295 q315 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q315) (@Eq.refl (Hy ℝ) q328) (Tropic.X.NF.atom q8 q20) (Tropic.X.NF.atom q8 q308) q329
   have q331 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q294 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q332 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q302 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q314) q295 q315 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q331 q322 q146
   have q333 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q332 q274
   have q334 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q23 q328) (Tropic.X.NF.atom q8 q23) q330 q333
   have q335 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q23 q328)) (Tropic.Op.leSub q8 q23 q328) (htail_lip q15 a sd a)
   have q336 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q270 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q337 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q270
   have q338 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q271 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q302 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q314)) q337 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q295 q315) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q336 q332 q146
   have q339 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q334 q335) q338
   have q340 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q337 q295
   have q341 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q322 q296
   have q342 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q341 q340
   have q343 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q256 q337
   have q344 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q126
   have q345 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q331 q344
   have q346 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q337 q256) q126
   have q347 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q343 q345 q346
   have q349 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q281
   have q350 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q336 q293 q146
   have q351 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q8) q281 q282 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q337 q256) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q281 q350 q349
   have q352 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q351 q124 q349
   have q357 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q255
   have q358 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q357 rfl
   have q359 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q133 rfl
   let q360 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q255
   let q361 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q121
   have q362 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q360 q361
   have q363 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q358 q359 q362
   let q365 := Tropic.Op.neg q8 q16
   have q366 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q293 q124 q146
   have q367 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q16) (@Eq.refl (Hy ℝ) q10) q259 q366
   have q368 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q135 q296
   have q369 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126) q279 q122 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q295 q295 q261 q368 q298
   have q370 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q20 q365) (Tropic.X.NF.atom q8 q20) q367 q369
   let q372 := Tropic.Op.sub q8 q20 q365
   have q374 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q301 q135 q146
   have q375 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126) q279 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q302 q122) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q261 q374 q146
   have q377 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q255 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q378 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q121 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q379 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q302 q126
   have q380 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q302 q122 q361 q126 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q302 q126) q378 q379
   have q381 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q302 q126)
   have q382 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q377 q380 q381
   have q383 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q331 q135 q146
   have q384 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q302 q126) q279 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q122) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q261 q383 q146
   have q396 := fun (q71 : ¬Tropic.Cmp q8 (Scale.v G) q19 q13) => have q81 := (fun (q79 : Tropic.Good q8 false false q18) => have q80 := (Tropic.Step.prod_left q8 q18 q18 q19 (Tropic.Op.powTwo q8 q18) q79 :);
     (Tropic.Step.cmp_z _ _ _ _ q71 q80 :) :); have q245 := (fun (q76 : Tropic.Cmp q8 q43 q18 q4) => have q101 := (Tropic.Mag.weak q8 q42 q59 q43 q18 (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q4
     (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q76 q81 (Tropic.Mag.leftMark _ _ _ _ q60) :); have q102 := (Tropic.Mag.times q8 q42 q59 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 4)))) q101 2 :); have q108 := (fun (q82 : Tropic.Promo q8 true q4 a) => have q83 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q82) (Tropic.Step.cmp_link _ _ _ _ q76 q81) :);
     have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 10 a 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) m q83 q98 :); have q100 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.times _ _ _ _ q99 2) :);
     have q103 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 10 a 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q82) (Tropic.Step.cmp_link _ _ _ _ q76 q81)
     (Tropic.Mag.leftMark _ _ _ _ q60) :); have q104 := (Tropic.Mag.plus _ _ _ _ q102 _ (Tropic.Mag.times _ _ _ _ q103 2) :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q59 _ (@Tropic.Mag.ofMul q8 q42 q18 _
     (@Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (@Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18) (@Tropic.Step.cmp_z q8 _ q19 q13 q71))) _ q104 :);
     have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q71 q14 _ (Tropic.Mag.plus _ _ _ _ q100 _ q105) (@Tropic.checked q8 q42 _ 33 rfl rfl) :);
     have q107 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q106 :); (Tropic.Mag.finish _ _ q107 :) :); have q111 := (Tropic.X.D.lack q8 q4 true a q110 (Tropic.X.NF.atom q8 a) q108 :); have q120 := (fun
     (q113 : Tropic.Promo q8 true q4 sd) => have q114 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q113) (Tropic.Step.cmp_link _ _ _ _ q76 q81) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (Walk.bound w) q114 q98 :); have q116 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.times _ _ _ _ q115 2) :);
     have q117 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q59 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _
     (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18) (@Tropic.Step.cmp_z q8 _ q19 q13 q71))) _ (@Tropic.Mag.plus q8 q42 q59 _ q102 _ (@Tropic.Mag.times q8 q42 q59 _ (@Tropic.Mag.weak q8 q42 q59 q43 q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) sd _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q113) (Tropic.Step.cmp_link _ _ _ _ q76 q81) (Tropic.Mag.leftMark _ _ _ _ q60)) 2)) :);
     have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q71 q14 _ (Tropic.Mag.plus _ _ _ _ q116 _ q117) (@Tropic.checked q8 q42 _ 33 rfl rfl) :);
     have q119 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q118 :); (Tropic.Mag.finish _ _ q119 :) :); have q123 := (Tropic.X.D.lack q8 q4 true sd q122 (Tropic.X.NF.atom q8 sd) q120 :);
     have q128 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q111 q112) (Tropic.X.D.negate _ _ _ _ _ q123 q124) q127 :); have q167 := (fun (q129 : Tropic.Cmp q8 q43 q4 q39) => have q142 := (Tropic.Step.cmp_link _ _ _ _ q129
     (Tropic.Step.cmp_link _ _ _ _ q76 q81) :); have q144 := (Tropic.Step.of_zero _ q143 true (Tropic.Op.maxComp q8 sd q131 q142) :); have q148 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q39 _ _ _ q141 q144) q147 :);
     have q159 := (fun (q130 : ¬Tropic.Promo q8 false q39 sd) => have q132 := (Tropic.X.D.lack q8 q39 false sd q122 (Tropic.X.NF.atom q8 sd) q130 :); have q152 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q132 q134) q148 q151 :); have q157 := (Tropic.Step.sign_zero _ q39 (Tropic.Op.maxX q8 sd q131) (Tropic.X.D.doneNeg _ _ _ _ _ q152 q156 q154) :); (Tropic.Step.cmp_link _ _ _ _ q129
     (Tropic.Step.cmp_link _ _ _ _ q76 q81) q157 :) :); have q160 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (Walk.bound w) (Tropic.Step.cmp_link _ q43 _ _ q160 q142) q98 :); have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q161 2) _ (@Tropic.Mag.ofUnit q8 q42 q59 _
     (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18)
     (@Tropic.Step.cmp_z q8 _ q19 q13 q71))) :); have q163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q42 q59 _ (@Tropic.Mag.weak q8 q42 q59 q43 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q39 _
     (@Tropic.spot_intro q8 q42 26 q39 33 rfl rfl) q129 (Tropic.Step.cmp_link _ _ _ _ q76 q81) (Tropic.Mag.leftMark _ _ _ _ q60)) 2) _ (@Tropic.Mag.times q8 q42 q59 _ (@Tropic.Mag.weak q8 q42 q59 q43 q39 _
     (@Tropic.spot_intro q8 q42 26 q39 33 rfl rfl) sd _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) q160 q142 (Tropic.Mag.leftMark _ _ _ _ q60)) 2) :); have q164 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q162) _
     (Tropic.Mag.plus _ _ _ _ q102 _ q163) :); have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q71 q14 _ q164
     (@Tropic.checked q8 q42 _ 33 rfl rfl) :); have q166 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q165 :); (Tropic.Mag.finish _ _ q166 :) :); have q169 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q156 q167) q168 :); have q217 := (fun (q78 : ¬Tropic.Cmp q8 q43 q4 q40) => have q178 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q175 q78) q177 :);
     have q206 := (Tropic.X.D.plus _ _ _ _ _ _ q169 (Tropic.X.D.plus _ _ _ _ _ _ q178 q193 q199) q205 :); have q210 := (Tropic.X.D.plus q8 true q4 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q125 q126) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q110 q203) q195 q128 q206 q209 :); have q212 := (Tropic.X.D.doneNeg _ _ _ _ _ q210 (Tropic.X.NF.atom q8 q4) q211 :); have q214 := (Tropic.Step.prod_sign q8 q4 q18 q213 (@Eq.refl (Hy ℝ) q213) true false q212
     (And.left (htail_bounds q15 a)) :); (Tropic.Step.prod_nz q8 q4 q18 q213 (@Eq.refl (Hy ℝ) q213) (Tropic.Step.cmp_link _ _ _ _ q76 q81) q81 (Tropic.Step.sign_zero _ _ q215 q214) :) :); have q225 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q217) (Tropic.Step.cmp_link _ _ _ _ q76 q81) :); have q227 := (Tropic.Step.of_zero _ q226 true (Tropic.Op.maxComp q8 a q218 q225) :); have q229 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ q40 _ _ _ q224 q227) q228 :); have q237 := (fun (q77 : ¬Tropic.Promo q8 false q40 a) => have q219 := (Tropic.X.D.lack q8 q40 false a q110 (Tropic.X.NF.atom q8 a) q77 :); have q233 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q219 q221) q229 q232 :); have q235 := (Tropic.Step.sign_zero _ q40 (Tropic.Op.maxX q8 a q218) (Tropic.X.D.doneNeg _ _ _ _ _ q233 q175 q234) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q217) (Tropic.Step.cmp_link _ _ _ _ q76 q81) q235 :) :); have q238 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q237) :); have q239 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 10 a 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) m (Tropic.Step.cmp_link _ q43 _ _ q238 q225) q98 :); have q240 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q239 2) _
     (@Tropic.Mag.ofUnit q8 q42 q59 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18)
     (@Tropic.Step.cmp_z q8 _ q19 q13 q71))) :); have q241 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q42 q59 _ (@Tropic.Mag.weak q8 q42 q59 q43 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q40 _
     (@Tropic.spot_intro q8 q42 27 q40 33 rfl rfl) (Classical.byContradiction q217) (Tropic.Step.cmp_link _ _ _ _ q76 q81) (Tropic.Mag.leftMark _ _ _ _ q60)) 2) _ (@Tropic.Mag.times q8 q42 q59 _ (@Tropic.Mag.weak q8 q42 q59 q43 q40 _
     (@Tropic.spot_intro q8 q42 27 q40 33 rfl rfl) a _ (Tropic.spot_intro q8 q42 10 a 33 rfl rfl) q238 q225 (Tropic.Mag.leftMark _ _ _ _ q60)) 2) :); have q242 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q240) _
     (Tropic.Mag.plus _ _ _ _ q102 _ q241) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q71 q14 _ q242
     (@Tropic.checked q8 q42 _ 33 rfl rfl) :); have q244 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q243 :); (Tropic.Mag.finish _ _ q244 :) :); have q246 := (Tropic.X.D.small q8 true q18 true q4 q184
     (Tropic.X.NF.atom q8 q4) q245 :); have q254 := (fun (q247 : Tropic.Promo q8 true q18 q16) => have q248 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q247) q81 :); have q249 := (Tropic.Mag.strong _ _ q59 _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q248 :); have q250 := (Tropic.Mag.plus _ _ _ _ q73 _
     (Tropic.Mag.times _ _ _ _ q249 2) :); have q251 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q59 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _
     (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18) (@Tropic.Step.cmp_z q8 _ q19 q13 q71))) _ (@Tropic.Mag.times q8 q42 q59 _ (@Tropic.Mag.weak q8 q42 q59 q43 q18 _
     (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q247) q81 (Tropic.Mag.leftMark _ _ _ _ q60)) 2) :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q71 q14 _ (Tropic.Mag.plus _ _ _ _ q250 _ q251) (@Tropic.checked q8 q42 _ 33 rfl rfl) :); have q253 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q64 q70) q252 :); (Tropic.Mag.finish _ _ q253 :) :); have q263 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q8 q18 true q16 q260 q259 q254) q262 :); have q292 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q246 q190) (Tropic.X.D.plus _ _ _ _ _ _ q263 q277 q287) q291 :); have q326 := (fun (q306 : Tropic.Cmp q8 q43 q18 q309) => Tropic.Step.cmp_link _ _ _ _ q306 q81 (Classical.byContradiction q324) :);
     have q327 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q319 q326) q320 :); have q356 := (fun (q75 : ¬Tropic.Cmp q8 q43 q18 q21) => have q305 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q300 q75) q304 :); have q348 := (Tropic.X.D.plus _ _ _ _ _ _ q305 (Tropic.X.D.plus _ _ _ _ _ _ q327 q339 q342) q347 :); have q353 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q292 q348 q352) (Tropic.X.NF.atom q8 q18) q269 :); have q354 := (Tropic.Step.sign_zero q8 q18 (@And.left _ _ (@htail_bounds q15 a)) q353 :); have q355 := (Tropic.Step.prod_left q8 q18 q18 q19
     (Tropic.Op.powTwo q8 q18) q354 :); (Tropic.Step.cmp_z _ _ _ _ q71 q355 :) :); have q371 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q81 :); have q373 := (Tropic.Step.of_zero _ q372 true
     (Tropic.Op.maxComp q8 q16 q365 q371) :); have q376 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q370 q373) q375 :); have q388 := (fun (q74 : ¬Tropic.Promo q8 false q21 q16) =>
     have q364 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q74) q363 :); have q385 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q364 q376 q382) q300 q384 :);
     have q386 := (Tropic.Step.sign_zero _ q21 (@Tropic.Op.maxX q8 q16 _) q385 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q81 q386 :) :); have q389 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q388) :); have q390 := (Tropic.Mag.strong _ _ q59 _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w))
     (Tropic.Step.cmp_link _ q43 _ _ q389 q371) :); have q391 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.times _ _ _ _ q390 2) :); have q392 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q42 q59 _
     (@Tropic.Mag.weak q8 q42 q59 q43 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q356) q81 (Tropic.Mag.leftMark _ _ _ _ q60)) 2) _
     (@Tropic.Mag.times q8 q42 q59 _ (@Tropic.Mag.weak q8 q42 q59 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q389 q371 (Tropic.Mag.leftMark _ _ _ _ q60)) 2) :);
     have q393 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q59 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _
     (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18) (@Tropic.Step.cmp_z q8 _ q19 q13 q71))) _ q392 :); have q394 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q71 q14 _ (Tropic.Mag.plus _ _ _ _ q391 _ q393) (@Tropic.checked q8 q42 _ 33 rfl rfl) :); have q395 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q394 :);
     (Tropic.Mag.finish _ _ q395 :)
   have q397 := Tropic.Op.impApp _ _ (@Scale.res_approx G q19) (Classical.byContradiction q396)
   have q398 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q38) (@Iff.refl _) q397
   have q403 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q264 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q410 := Tropic.Step.prod_sign q8 q4 q24 q25 rfl false false (And.left (htail_bounds sd a)) (Tropic.Op.maxX q8 q22 q26)
   let q417 := Tropic.Mag.join q8 q43 q2
   have q418 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q417)
   have q425 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q357 rfl
   have q426 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q133 rfl
   let q427 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q255
   let q428 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q121
   have q429 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q427 q428
   have q430 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q425 q426 q429
   have q432 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q269 q190 q146
   have q433 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q22) (@Eq.refl (Hy ℝ) q10) q268 q432
   have q434 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q265 q271 q281 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q271 q403 q272
   have q435 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q265 q271) q195 q281 q184 q271 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q271 q434 q211 q274
   have q436 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q23 q26) (Tropic.X.NF.atom q8 q23) q433 q435
   have q437 := Tropic.X.D.good _ true q24 false _ _ q436 (Tropic.Op.maxY q8 q22 q26)
   have q438 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q428 q195
   have q439 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q427 q271
   let q440 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q271 q427
   have q441 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q265 q440
   have q442 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q439 q441
   have q443 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q265 q440) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q195 q428)
   have q444 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q442 q438 q443
   have q445 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q357 rfl
   have q446 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q294
   have q447 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q446 (@Eq.refl Bool true)
   have q448 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q133 rfl
   let q449 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q294
   have q450 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q449 q361
   have q451 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q447 q448 q450
   have q452 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q360 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q449 q361)
   have q453 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q445 q451 q452
   have q455 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q270
   have q456 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q455 (@Eq.refl Bool true)
   have q457 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q446 rfl
   have q458 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q314
   have q459 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q458 rfl
   let q460 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q294
   have q461 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q460 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q314)
   have q462 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q457 q459 q461
   let q463 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q270
   have q464 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q463 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q460 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q314))
   have q465 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q456 q462 q464
   have q466 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.good q8 _ q24 _ _ _ q334 q335) q465
   have q467 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q324)
   have q468 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q458 rfl
   have q469 := Tropic.X.D.scale q8 true q24 true 2 0 q315 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q314) (Tropic.X.D.good _ _ q24 _ _ _ q319 q467) q468
   have q470 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q463 q460
   have q471 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q314 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q472 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q460
   have q473 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q460 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q314) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q314) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q8)) q460 q471 q472
   have q474 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q473 q470
   have q475 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q360 q463
   have q476 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q294 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q477 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q361
   have q478 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q449 q361 q460 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q361 q476 q477
   have q479 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q463 q360) q361
   have q480 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q475 q478 q479
   have q482 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q121 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q483 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q482 q207
   have q484 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q270 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q485 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q255 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q486 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q337
   have q487 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q271 q427 q463 q360 q337 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q337 q484 q485 q486
   have q488 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q265 q337
   have q489 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q8) q265 q440 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q463 q360) q337 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q265 q337) q487 q488
   have q490 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q265 q337) q195
   have q491 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q489 q483 q490
   have q493 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q494 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q265 q337 q281 q271 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q403 q493 q146
   have q495 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q265 q337) q195 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q271) q184 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q494 q211 q146
   have q507 := Tropic.Mag.ofUnit _ _ q417 _ (Tropic.Mag.negUnit _ _ _ q72)
   have q509 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q417)
   have q520 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q183
   have q521 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q520 rfl
   have q522 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q264
   have q523 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q522 (@Eq.refl Bool true)
   have q524 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q455 rfl
   let q525 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q264
   let q526 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q270
   have q527 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q525 q526
   have q528 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q523 q524 q527
   have q529 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q525 q526) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q183)
   have q530 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q528 q521 q529
   have q532 := Tropic.X.D.good _ true q4 false _ _ q436 (Tropic.Op.maxY q8 q22 q26)
   have q533 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q520 rfl
   have q534 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q522 rfl
   have q535 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q455 rfl
   let q536 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q270
   have q537 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q525 q536
   have q538 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q534 q535 q537
   have q539 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q525 q536) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q183)
   have q540 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q538 q533 q539
   have q541 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q264 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q542 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q270 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q543 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q525 q526 q525 q536 q265 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q265 q541 q542 q266
   have q544 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q183 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q545 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q265 q195
   have q546 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q525 q526) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q183) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q525 q536) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q183) q265 q195 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q265 q195) q543 q544 q545
   have q548 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q269 q196
   have q555 := Tropic.Step.square q8 q18 q19 (Tropic.Op.powTwo q8 q18)
   have q564 := Tropic.Step.prod_sign q8 q18 q27 q41 rfl false false (And.left (htail_bounds q15 a)) (Tropic.Op.maxY q8 q22 q26)
   have q577 := Tropic.X.D.good _ true q27 false _ _ q276 (Tropic.Op.maxX q8 q22 q26)
   have q578 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q428 q184
   have q579 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q281 q440
   have q580 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q281 q271 q427 q440 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q440) q439 q579
   have q581 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q440) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q184 q428)
   have q582 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q580 q578 q581
   have q584 := Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q8 _ q27 _ 2 0 q315 _ (@Tropic.X.D.good q8 _ q27 _ q309 q315 q319 q467) q468) (@Tropic.X.D.scale q8 _ q27 _ 2 0 _ _ (@Tropic.X.D.good q8 _ q27 _ _ _ q334 q335) q465) q474
   have q585 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q184
   have q586 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q482 q585
   have q587 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q281 q337
   have q588 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q8) q281 q440 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q463 q360) q337 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q337) q487 q587
   have q589 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q337) q184
   have q590 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q588 q586 q589
   have q592 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q269 q493 q146
   have q593 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q337) q184 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q265 q271) q195 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q592 q190 q146
   have q614 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q42 _ q43 q30 _ (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl) q2 _ (Tropic.spot_intro q8 q42 16 q2 33 rfl rfl) (Tropic.Step.cost_ub _ _ q93) q88 (@Tropic.Mag.leftMark q8 _ q43 q31
     (@Tropic.Mag.rootMark q8 _))) _ (@Tropic.Mag.marked q8 q42 _ q31 _ (@Tropic.spot_intro q8 q42 17 _ 33 rfl rfl) (@Tropic.Mag.rightMark q8 _ q43 q31 (@Tropic.Mag.rootMark q8 _)))
   have q618 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q59 _ q72) _ (@Tropic.Mag.plus q8 q42 q59 _ (@Tropic.Mag.marked q8 q42 q59 q2 _ (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl) q98) _ (@Tropic.Mag.weak q8 q42 q59 q43 q2 _
     (Tropic.spot_intro q8 q42 16 q2 33 rfl rfl) q30 _ (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl) (@Tropic.Step.cost_lb q8 q2) q95 (Tropic.Mag.leftMark _ _ _ _ q60)))
   have q621 := fun (q617 : ¬Tropic.Cmp q8 (Scale.v G) q2 q13) => have q619 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 16 q2 33 rfl rfl) q617 q14 _ q618
     (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); have q620 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q619 :); (Tropic.Mag.finish _ _ q620 :)
   have q622 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q621)
   have q623 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q35) (@Iff.refl _) q622
   have q626 := fun (q616 : Tropic.Cmp q8 q43 q2 q35) => have q624 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 22 q35 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q623
     (Tropic.Step.cmp_link _ _ _ _ q616 q95) _ (@Tropic.Mag.plus q8 q42 q59 _ (@Tropic.Mag.plus q8 q42 q59 _ q73 _ (@Tropic.Mag.scaleLB q8 q42 q59 q2 _ (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl))) _ (@Tropic.Mag.plus q8 q42 q59 _ q94 _
     (@Tropic.Mag.weak q8 q42 q59 q43 q2 _ (Tropic.spot_intro q8 q42 16 q2 33 rfl rfl) q35 _ (Tropic.spot_intro q8 q42 22 q35 33 rfl rfl) q616 q95 (Tropic.Mag.leftMark _ _ _ _ q60)))) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); have q625 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q624 :); (Tropic.Mag.finish _ _ q625 :)
   let q627 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q628 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q627 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q629 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q630 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q628 q629
   have q631 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q31) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q31) q630
   have q632 := Tropic.X.D.small q8 false q2 false q35 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q627) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) q631 q626
   have q634 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q627 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q635 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q627) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q627) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) q634 q629
   have q638 := fun (q615 : ¬Tropic.Cmp q8 q43 q2 q31) => have q633 := (Tropic.X.D.small q8 false q2 false q31 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q627) (Tropic.X.NF.atom q8 q31) q615 :);
     have q636 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q633 q632 q635) (Tropic.X.NF.atom q8 q2) :); (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.cost_ub _ _ q93) q88 q636 :)
   have q639 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q638) q95
   have q640 := Tropic.spot_intro q8 q42 17 (Tropic.Step.cost q8 q31) 33 rfl rfl
   let q641 := Tropic.Mag.join q8 q43 q31
   have q642 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q641)
   have q643 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q42 18 q31 33 rfl rfl) _ _ q640 (Tropic.Step.cost_lb q8 q31) q639 q642
   have q644 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 16 q2 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 18 q31 33 rfl rfl) (Classical.byContradiction q638) q95 q642
   have q645 := Tropic.Mag.plus _ _ _ _ q614 _ (Tropic.Mag.plus _ _ _ _ q643 _ q644)
   have q646 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q42 15 q30 33 rfl rfl) _ q645 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true))
   have q647 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@And.right _ _ (@QS_cmp _)) q12 q646
   have q648 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 1 q9 33 rfl rfl) q44 q14 _ q647 q46
   have q651 := fun (q649 : Tropic.Cmp q8 q31 q13 q34) => Iff.mp (@Iff.refl _) energy (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q649)
   let q655 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q656 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q655 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q657 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q658 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q657
   have q659 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q658
   have q660 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q656 q659
   have q661 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q32 q33) (Tropic.X.NF.atom q8 q32) (Tropic.X.NF.atom q8 q33) q660
   let q662 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q658 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q655)
   have q664 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q657 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q665 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q664 q656 q146
   let q666 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q667 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q666 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q668 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q655
   have q669 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q668
   have q670 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q667 q669
   have q671 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q33 q37) (Tropic.X.NF.atom q8 q33) (Tropic.X.NF.atom q8 q37) q670
   have q672 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q33 q37)) (Tropic.Op.eqSub q8 q33 q37) (@Iff.mp _ _ (@RTrop.eq G _ _) op)
   have q673 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q655 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q674 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q667 q673 q146
   have q675 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q17 true _ _ q671 q672) q674
   let q676 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q657
   have q677 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q676
   have q678 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q673 q677
   let q679 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q666
   have q680 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q679 q676
   have q681 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q678 q680
   have q686 := fun (q684 : Tropic.Cmp q8 q31 q13 q36) => Iff.mp (@Iff.refl _) close_sq (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q684)
   have q690 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q658
   let q691 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q692 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q691 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q693 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q692 q690
   have q694 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q32 q3) (Tropic.X.NF.atom q8 q32) (Tropic.X.NF.atom q8 q3) q693
   let q695 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q691
   let q696 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q695 q658
   have q698 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q18 _ _ _ 1 1 q53
   have q699 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q698 rfl
   let q700 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q701 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q700
   have q702 := Tropic.X.NF.mul q8 q18 q18 q19 q265 q265 q701 (Tropic.Op.powTwo q8 q18) (Tropic.X.NF.atom q8 q18) (Tropic.X.NF.atom q8 q18) q699
   have q703 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q701
   have q704 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q667 q703
   have q705 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q19 q37) q702 (Tropic.X.NF.atom q8 q37) q704
   have q709 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q695 q701
   let q710 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q701 q695
   let q711 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q666
   have q712 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q710 q711
   have q713 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q709 q712
   have q714 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q710 q711) q658
   have q715 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q713 q714
   have q717 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q666 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q718 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q710
   have q719 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q710 q711 q679 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q710 q717 q718
   have q720 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q657 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q721 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q679 q676 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q710 q711) q658 q710 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q710 q719 q720 q718
   have q722 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q4 _ _ _ 1 q522
   have q723 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q722 (@Eq.refl Bool true)
   have q724 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q4 _ _ _ 1 q455
   have q725 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q724 (@Eq.refl Bool true)
   let q726 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 (nat_lit 1) q264
   let q727 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q726
   let q728 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 (nat_lit 1) q270
   let q729 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q728
   have q730 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q727 q729
   have q731 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q723 q725 q730
   let q732 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q4 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q733 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q732
   have q734 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q729 q727) q733
   have q735 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q731 q55 q734
   have q736 := Tropic.X.NF.mul _ q4 _ q25 _ _ _ rfl (Tropic.X.NF.atom q8 q4) q276 q735
   have q743 := Tropic.Step.prod_sign q8 q18 q24 q29 rfl false false (And.left (htail_bounds q15 a)) (Tropic.Op.maxX q8 q22 q26)
   have q772 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q732
   have q773 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q772 rfl
   have q774 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q728
   have q775 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q774 (@Eq.refl Bool true)
   have q776 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q726
   have q777 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q776 (@Eq.refl Bool true)
   let q778 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q728
   let q779 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q726
   have q780 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q778 q779
   have q781 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q775 q777 q780
   have q782 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q732) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q778 q779)
   have q783 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q773 q781 q782
   have q785 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q54 rfl
   have q786 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q722 rfl
   let q787 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q726
   have q788 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q787 q729
   have q789 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q786 q725 q788
   let q790 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q732
   have q791 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q729 q787) q790
   have q792 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q789 q785 q791
   have q793 := Tropic.X.NF.mul _ q4 _ q28 _ _ _ (@Eq.refl (Hy ℝ) q28) (Tropic.X.NF.atom q8 q4) q436 q792
   have q794 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q772 rfl
   have q795 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q774 rfl
   have q796 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q776 rfl
   let q797 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q728
   have q798 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q797 q779
   have q799 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q795 q796 q798
   have q800 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q732) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q797 q779)
   have q801 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q794 q799 q800
   have q803 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q732 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q804 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q728 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q805 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q726 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q806 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q727
   have q807 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q778 q779 q797 q779 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q727 q727 q804 q805 q806
   have q808 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q733 q727
   have q809 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q732) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q778 q779) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
     (⟨1, 0, 1⟩) q732) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q797 q779) q733 q727 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q733 q727) q803 q807 q808
   have q810 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q264
   have q811 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q8) q4 q264 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) q264 1 q810
   have q812 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q811 (@Eq.refl Bool true)
   have q813 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q698 rfl
   have q814 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q18 _ _ _ 1 q455
   have q815 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q814 (@Eq.refl Bool true)
   let q816 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q700
   let q817 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) q270
   let q818 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q817
   have q819 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q816 q818
   have q820 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q813 q815 q819
   have q821 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q816 q818) q787
   have q822 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q820 q812 q821
   have q823 := Tropic.X.NF.mul _ q18 _ q29 _ _ _ rfl (Tropic.X.NF.atom q8 q18) q276 q822
   have q832 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q520 rfl
   have q833 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q522 rfl
   let q834 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q264
   have q835 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q834 q536
   have q836 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q833 q535 q835
   have q837 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q834 q536) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q183)
   have q838 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q836 q832 q837
   have q842 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q520 rfl
   have q843 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q522 rfl
   have q844 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q834 q526
   have q845 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q8) q265 q271 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) q834 q526 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q834 q526) q843 q524 q844
   have q846 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q834 q526) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q183)
   have q847 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q845 q842 q846
   have q849 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q264 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q850 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q270 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q851 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q834 q536 q834 q526 q281 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q281 q849 q850 q349
   have q852 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q183 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q853 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q281 q184
   have q854 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q834 q536) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q183) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q834 q526) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q183) q281 q184 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q184) q851 q852 q853
   have q856 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q211 q349
   have q867 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q776 rfl
   have q868 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q700
   have q869 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q868 (@Eq.refl Bool true)
   have q870 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q817
   have q871 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q870 (@Eq.refl Bool true)
   let q872 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q700
   let q873 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q817
   have q874 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q872 q873
   have q875 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q869 q871 q874
   let q876 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q726
   have q877 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q872 q873) q876
   have q878 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q875 q867 q877
   have q880 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q811 rfl
   have q881 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q701 q818
   have q882 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q8) q265 q271 q265 q701 q818 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q701 q818) q699 q815 q881
   have q883 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q701 q818) q727
   have q884 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q882 q880 q883
   have q885 := Tropic.X.NF.mul _ q18 _ q41 _ _ _ (@Eq.refl (Hy ℝ) q41) (Tropic.X.NF.atom q8 q18) q436 q884
   have q886 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q776 rfl
   have q887 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q868 rfl
   have q888 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q870 rfl
   let q889 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q817
   have q890 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q872 q889
   have q891 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q887 q888 q890
   have q892 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q872 q889) q876
   have q893 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q891 q886 q892
   have q895 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q700 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
   have q896 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q817 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q897 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q816
   have q898 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q872 q873 q872 q889 q816 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q816 q895 q896 q897
   have q899 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q726 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q900 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q816 q787
   have q901 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q872 q873) q876 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q872 q889) q876 q816 q787 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q816 q787) q898 q899 q900
   have q902 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q733 q816
   have q903 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q726 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q904 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q816 q733)
   have q905 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q902 q903 q904
   have q907 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q700 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q908 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q695
   have q909 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q701 q695 q816 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q695 q907 q908
   have q910 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q695 q733
   have q911 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q816 q733 q710 q695 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q695 q733) q909 q910
   have q913 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q732 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q914 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q691
   have q915 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q914
   have q916 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q913 q915
   have q917 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q5) (Tropic.X.NF.atom q8 q3) q56 q916
   have q918 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q732 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q919 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q692 q918 q146
   have q943 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q695
   have q944 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q695 q733 q790 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q695 q913 q943
   have q945 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q691 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q946 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q945 q913 q146
   have q1089 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q110 q126
   have q1374 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q125 q138
   have q1375 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q138 q125) q195
   have q1376 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q1374 q197 q1375
   have q1377 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q125
   have q1378 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q153 q1377
   have q1379 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q125 q203
   have q1380 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q137) q122 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q138 q125) q195 q125 q203 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q125 q203) q1378 q202 q1379
   have q1382 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q112 q208 q196
   have q1399 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q695 q662
   have q1407 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q692 q664 q146
   have q1409 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q907 q667 q146
   have q1411 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q914 q816
   let q1412 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q816 q914
   have q1413 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q1412 q679
   have q1414 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q1411 q1413
   have q1415 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q1412 q679) q676
   have q1416 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q1414 q1415
   have q1417 := Tropic.X.D.good _ _ q19 _ _ _ q671 (Tropic.Step.of_zero _ _ false q672)
   have q1418 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q1412
   have q1419 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q1412 q679 q711 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q1412 q667 q1418
   have q1420 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q668 q676
   have q1421 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q1412 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q676 q668)
   have q1422 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q1419 q1420 q1421
   have q1424 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q692 q897
   have q1425 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q695 q662 q1412 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q676 q668) q816 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q816 q1424 q665 q897
   have q1426 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q700 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1440 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q711 q658
   have q1441 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q711 q668 q662 q658 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q711 q658) q660 q1440
   have q1443 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q790 q711
   have q1444 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q711 q790) q658
   have q1445 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q1443 q1444
   have q1449 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q679
   have q1450 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q8) q816 q679 q701 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q679 q907 q1449
   have q1452 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q914 q679
   have q1453 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q914 q679) q676
   have q1454 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q1452 q1453
   have q1456 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q790
   have q1457 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q8) q711 q790 q679 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q790 q667 q1456
   have q1458 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q914 q790
   let q1459 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q914 q790
   have q1460 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q914 q679 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q711 q790) q790 q1459 q1457 q1458
   have q1461 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q1459
   have q1462 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q1460 q664 q1461
   have q1513 := fun (q1 : ¬AlmostEq q2 q3 q5) => have q52 := (fun (q51 : ¬Tropic.Cmp q8 q2 q13 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q51) :); have q401 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q14 :);
     have q510 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) (Classical.byContradiction q52) q14 q509 :); have q654 := (fun (q613 : Tropic.Cmp q8 q43 q17 q34) =>
     have q652 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 19 q34 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q651 (Tropic.Step.cmp_link _ _ _ _ q613 q401) _ (@Tropic.Mag.plus q8 q42 q641 _
     (@Tropic.Mag.weak q8 q42 q641 q2 q13 _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) (Classical.byContradiction q52) q14 q646) _ (@Tropic.Mag.weak q8 q42 q641 q43 q17 _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q34 _ (Tropic.spot_intro q8 q42 19 q34 33 rfl rfl) q613 q401 q642)) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q648 q652) :) :); have q663 := (Tropic.X.D.small q8 false q17 true q34 q662 q661 q654 :); have q682 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q663 q665) q675 q681 :); have q689 := (fun
     (q683 : Tropic.Cmp q8 q43 q17 q36) => have q687 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 23 q36 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q686 (Tropic.Step.cmp_link _ _ _ _ q683 q401) _
     (@Tropic.Mag.plus q8 q42 q641 _ (@Tropic.Mag.weak q8 q42 q641 q2 q13 _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) (Classical.byContradiction q52) q14 q646) _
     (@Tropic.Mag.weak q8 q42 q641 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q36 _ (Tropic.spot_intro q8 q42 23 q36 33 rfl rfl) q683 q401 q642)) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q648 q687) :) :); have q697 := (Tropic.X.D.small q8 false q17 false q36 q696 q694 q689 :); have q708 := (fun (q706 : Tropic.Cmp q8 q43 q17 q38) => have q707 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q64 q70) (@Tropic.Mag.forceOut q8 q42 q59 _ q38 _ (Tropic.spot_intro q8 q42 24 q38 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q398 (@Tropic.Step.cmp_link q8 q43 q17 q38 q706 q401) _
     (@Tropic.Mag.plus q8 q42 q59 _ (@Tropic.Mag.weak q8 q42 q59 q2 q13 _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) (Classical.byContradiction q52) q14 q98) _
     (@Tropic.Mag.weak q8 q42 q59 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q38 _ (Tropic.spot_intro q8 q42 24 q38 33 rfl rfl) q706 q401 (Tropic.Mag.leftMark _ _ _ _ q60))) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true))) :); (Tropic.Mag.finish _ _ q707 :) :); have q716 := (Tropic.X.D.plus _ _ _ _ _ _ q697 (Tropic.X.D.small _ false _ false _ _ q705 q708) q715 :); have q1391 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) (Classical.byContradiction q52) q14 q646 :); have q1431 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) (Classical.byContradiction q52) q14 q98 :); have q1438 := (fun (q57 : Tropic.Cmp q8 q43 q17 q5) => have q409 := (fun (q407 : Tropic.Good q8 false false q4) =>
     have q408 := (Tropic.Step.prod_left q8 q4 q4 q5 (Tropic.Op.powTwo q8 q4) q407 :); (Tropic.Step.cmp_link _ _ _ _ q57 q401 q408 :) :); have q413 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 _ _ (@Tropic.Mag.ofMul q8 q42 q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q5 _ (@Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) (Tropic.Op.powTwo q8 q4) (@Tropic.Step.cmp_link q8 q43 q17 q5 q57 q401))) _
     (@Tropic.Mag.weak q8 q42 _ q2 q13 _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q17 _ (@Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) (Classical.byContradiction q52) q14 (@Tropic.Mag.rightMark q8 _ q43 q2 (@Tropic.Mag.rootMark q8 _))) :);
     have q414 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 _ _ (Tropic.Mag.negUnit _ _ _ q72)) _ q413 :); have q508 := (Tropic.Mag.plus _ _ _ _ q507 _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q5 _ (@Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) (Tropic.Op.powTwo q8 q4) (@Tropic.Step.cmp_link q8 q43 q17 q5 q57 q401))) :);
     have q513 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q57 q401 q418 :); have q519 := (fun (q404 : Tropic.Cmp q8 q43 q4 q24) =>
     have q416 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q8 q42 _ q43 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (@Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q404 q409 (@Tropic.Mag.leftMark q8 _ q43 q2
     (@Tropic.Mag.rootMark q8 _))) 2 :); have q424 := (fun (q411 : Tropic.Promo q8 true q24 q16) => have q412 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q411) (Tropic.Step.cmp_link _ _ _ _ q404 q409) :);
     have q415 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q8 q42 _ q2 q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q412) _
     (@Tropic.Mag.weak q8 q42 _ q43 q17 _ (@Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q5 _ (@Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q57 q401 (@Tropic.Mag.leftMark q8 _ q43 q2 (@Tropic.Mag.rootMark q8 _))) :);
     have q419 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q411) (Tropic.Step.cmp_link _ _ _ _ q404 q409) q418 :);
     have q420 := (Tropic.Mag.plus _ _ _ _ q416 _ (Tropic.Mag.times _ _ _ _ q419 2) :); have q421 := (Tropic.Mag.plus _ _ _ _ q414 _ (Tropic.Mag.plus _ _ _ _ q415 _ q420) :); have q422 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q412 _ q421 (@Tropic.checked q8 q42 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q47 q422) :) :); have q431 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q424) q430 :); have q498 := (fun (q406 : ¬Tropic.Cmp q8 q43 q24 q21) =>
     have q454 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q406) q453 :); have q481 := (Tropic.X.D.plus _ _ _ _ _ _ q454 (Tropic.X.D.plus _ _ _ _ _ _ q469 q466 q474) q480 :);
     have q492 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q431 q437 q444) q481 q491 :); have q496 := (Tropic.Step.prod_sign q8 q4 q24 q25 (@Eq.refl (Hy ℝ) q25) false true (And.left (htail_bounds sd a))
     (Tropic.X.D.doneNeg _ _ _ _ _ q492 q276 q495) :); (Tropic.Step.prod_nz q8 q4 q24 q25 (@Eq.refl (Hy ℝ) q25) q409 (Tropic.Step.cmp_link _ _ _ _ q404 q409) (Tropic.Step.sign_zero _ _ q410 q496) :) :);
     have q499 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q498) (Tropic.Step.cmp_link _ _ _ _ q404 q409) :); have q500 := (Tropic.Step.of_zero _ q372 true (Tropic.Op.maxComp q8 q16 q365 q499) :);
     have q501 := (Tropic.X.D.good q8 true q21 true q372 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q500 :); have q505 := (fun
     (q405 : ¬Tropic.Promo q8 false q21 q16) => have q502 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q405) q363) (Tropic.X.D.negate _ _ _ _ _ q501 q375) q382 :);
     have q503 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365) (Tropic.X.D.doneNeg _ _ _ _ _ q502 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q498)
     (Tropic.Step.cmp_link _ _ _ _ q404 q409) q503 :) :); have q506 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q505) :); have q511 := (Tropic.Mag.strong _ _ q417 _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q506 q499) :); have q512 := (Tropic.Mag.plus _ _ _ _ q508 _ (Tropic.Mag.plus _ _ _ _ q510 _ q511) :);
     have q514 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q506 q499 q418) 2) _ q513 :);
     have q515 := (Tropic.Mag.plus _ _ _ _ q416 _ (@Tropic.Mag.times q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl)
     (Classical.byContradiction q498) (Tropic.Step.cmp_link _ _ _ _ q404 q409) q418) 2) :); have q516 := (Tropic.Mag.plus _ _ _ _ q512 _ (Tropic.Mag.plus _ _ _ _ q514 _ q515) :); have q517 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q506 q499) _ q516 (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q517) :) :); have q531 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q276 q519) q530 :);
     have q547 := (Tropic.X.D.plus _ _ _ _ _ _ q531 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q532 q540) q546 :); have q553 := (fun (q400 : ¬Tropic.Cmp q8 q43 q4 q18) => have q402 := (Tropic.X.D.small q8 true q4 true q18 q265
     (Tropic.X.NF.atom q8 q18) q400 :); have q549 := (Tropic.X.D.plus q8 true q4 q281 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q265 q195) q195 (Tropic.X.D.negate q8 true q4 q265 q281 q402 q403) q547 q548 :);
     have q550 := (Tropic.X.D.doneNeg _ _ _ _ _ q549 (Tropic.X.NF.atom q8 q4) q211 :); have q551 := (Tropic.Step.sign_zero q8 q4 (And.left (htail_bounds sd a)) q550 :); have q552 := (Tropic.Step.prod_left q8 q4 q4 q5
     (Tropic.Op.powTwo q8 q4) q551 :); (Tropic.Step.cmp_link _ _ _ _ q57 q401 q552 :) :); have q554 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q553) q409 :); have q925 := (Tropic.Mag.ofUnit _ _ q43 _
     (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18)
     (@Tropic.Step.prod_nz q8 q18 q18 q19 (Tropic.Op.powTwo q8 q18) q554 q554))) :); have q926 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) (Tropic.Op.powTwo q8 q4) (@Tropic.Step.cmp_link q8 q43 q17 q5 q57 q401))) _ q925 :); have q933 := (Tropic.Step.prod_nz q8 q18 q18 q19
     (Tropic.Op.powTwo q8 q18) q554 q554 :); have q1387 := (fun (q556 : Tropic.Promo q8 true q19 q3) => have q934 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q556) q933 :); have q957 := (fun
     (q557 : Tropic.Promo q8 false q4 a) => have q567 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q557) q409 :); have q568 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 10 a 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) m q567 q509 :); have q569 := (Tropic.Mag.plus _ _ _ _ q507 _ (Tropic.Mag.plus _ _ _ _ q510 _ q568) :); have q570 := (Tropic.Mag.weak _ _ _ q43 _ _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 10 a 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q557) q409 q418 :); have q610 := (fun (q558 : Tropic.Cmp q8 q43 q17 q28) => have q563 := (fun
     (q561 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ _ _ _ q558 q401 (Tropic.Step.prod_right _ q4 _ q28 rfl q561) :); have q571 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q43 q17 q28 q558 q401))) _ q570 :); have q575 := (fun
     (q565 : Tropic.Promo q8 true q27 q16) => have q566 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q565) q563 :); have q572 := (Tropic.Mag.plus _ _ _ _ q571 _ (@Tropic.Mag.plus q8 q42 q417 _
     (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) q558 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q27 _
     (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q565) q563 q418)) :); have q573 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q566 _ (Tropic.Mag.plus _ _ _ _ q569 _ q572) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q573) :) :); have q576 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q575) q430 :); have q596 := (fun
     (q560 : ¬Tropic.Cmp q8 q43 q27 q21) => have q583 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q560) q453 :); have q591 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q576 q577 q582)
     (Tropic.X.D.plus _ _ _ _ _ _ q583 q584 q480) q590 :); have q594 := (Tropic.Step.prod_sign q8 q18 q27 q41 (@Eq.refl (Hy ℝ) q41) false true (And.left (htail_bounds q15 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q591 q436 q593) :);
     (Tropic.Step.prod_nz _ q18 _ _ rfl q554 q563 (Tropic.Step.sign_zero _ _ q564 q594) :) :); have q597 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q596) q563 :); have q598 := (Tropic.Step.of_zero _ q372 true
     (Tropic.Op.maxComp q8 q16 q365 q597) :); have q599 := (Tropic.X.D.good q8 true q21 true q372 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q598 :);
     have q603 := (fun (q559 : ¬Tropic.Promo q8 false q21 q16) => have q600 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q559) q363)
     (Tropic.X.D.negate _ _ _ _ _ q599 q375) q382 :); have q601 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365) (Tropic.X.D.doneNeg _ _ _ _ _ q600 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q596) q563 q601 :) :); have q604 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q603) :); have q605 := (Tropic.Mag.plus _ _ _ _ q568 _ (@Tropic.Mag.ofUnit q8 q42 q417 _
     (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q43 q17 q28 q558 q401))) :);
     have q606 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q507 _ q510) _ q605 :); have q607 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q570 _ (@Tropic.Mag.weak q8 q42 q417 q43 q21 _
     (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q604 q597 q418)) _ (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q28 _
     (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) q558 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl)
     (Classical.byContradiction q596) q563 q418)) :); have q608 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q604 q597) _ (Tropic.Mag.plus _ _ _ _ q606 _ q607) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q47 q608) :) :); have q771 := (fun (q737 : Tropic.Cmp q8 q43 q17 q25) => have q742 := (fun (q740 : Tropic.Good q8 false false q24) => Tropic.Step.cmp_link _ _ _ _ q737 q401
     (Tropic.Step.prod_right _ q4 _ q25 rfl q740) :); have q746 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _ (@Tropic.spot_intro q8 q42 11 q25 33 (@Eq.refl (Hy ℝ) q25) rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q8 q43 q17 q25 q737 q401))) _ q570 :); have q750 := (fun
     (q744 : Tropic.Promo q8 true q24 q16) => have q745 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q744) q742 :); have q747 := (Tropic.Mag.plus _ _ _ _ q746 _ (@Tropic.Mag.plus q8 q42 q417 _
     (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q25 _ (@Tropic.spot_intro q8 q42 11 q25 33 (@Eq.refl (Hy ℝ) q25) rfl) q737 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q744) q742 q418)) :); have q748 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q745 _ (Tropic.Mag.plus _ _ _ _ q569 _ q747) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q748) :) :); have q751 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q750) q430 :); have q757 := (fun
     (q739 : ¬Tropic.Cmp q8 q43 q24 q21) => have q752 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q739) q453 :); have q753 := (Tropic.X.D.plus _ _ _ _ _ _ q752
     (Tropic.X.D.plus _ _ _ _ _ _ q469 q466 q474) q480 :); have q754 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q751 q437 q444) q753 q491 :); have q755 := (Tropic.Step.prod_sign q8 q18 q24 q29 (@Eq.refl
     (Hy ℝ) q29) false true (And.left (htail_bounds q15 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q754 q276 q495) :); (Tropic.Step.prod_nz _ q18 _ _ rfl q554 q742 (Tropic.Step.sign_zero _ _ q743 q755) :) :);
     have q758 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q757) q742 :); have q759 := (Tropic.Step.of_zero _ q372 true (Tropic.Op.maxComp q8 q16 q365 q758) :); have q760 := (Tropic.X.D.good q8 true q21 true q372
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q759 :); have q764 := (fun (q738 : ¬Tropic.Promo q8 false q21 q16) => have q761 := (Tropic.X.D.plus _ _ _ _ _ _
     (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q738) q363) (Tropic.X.D.negate _ _ _ _ _ q760 q375) q382 :); have q762 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365)
     (Tropic.X.D.doneNeg _ _ _ _ _ q761 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q757) q742 q762 :) :); have q765 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q764) :);
     have q766 := (Tropic.Mag.plus _ _ _ _ q568 _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _
     (@Tropic.spot_intro q8 q42 11 q25 33 (@Eq.refl (Hy ℝ) q25) rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q8 q43 q17 q25 q737 q401))) :); have q767 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q507 _ q510) _ q766 :);
     have q768 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q570 _ (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q765 q758 q418)) _
     (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q25 _ (@Tropic.spot_intro q8 q42 11 q25 33 (@Eq.refl (Hy ℝ) q25) rfl) q737 q401 q418) _
     (@Tropic.Mag.weak q8 q42 q417 q43 q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q757) q742 q418)) :); have q769 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q765 q758) _ (Tropic.Mag.plus _ _ _ _ q767 _ q768)
     (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q769) :) :); have q784 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q736 q771) q783 :);
     have q802 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q793 q610) q801 :); have q866 := (fun (q824 : Tropic.Cmp q8 q43 q17 q29) => have q827 := (fun (q825 : Tropic.Good q8 false false q24) =>
     Tropic.Step.cmp_link _ _ _ _ q824 q401 (Tropic.Step.prod_right _ q18 _ q29 rfl q825) :); have q828 := (Tropic.Step.prod_nz q8 q4 q24 q25 (@Eq.refl (Hy ℝ) q25) q409 q827 :); have q829 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _
     (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) q828))) _ (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q29 _ (@Tropic.spot_intro q8 q42 14 q29 33 (@Eq.refl (Hy ℝ) q29) rfl) (@Eq.refl (Hy ℝ) q29) (@Tropic.Step.cmp_link q8 q43 q17 q29 q824 q401))) :); have q841 := (fun
     (q839 : Tropic.Cmp q8 q43 q18 q27) => Tropic.Step.cmp_link _ _ _ _ q839 q554 (Tropic.Op.maxComp q8 q22 q26 q827) :); have q848 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q436 q841) q847 :);
     have q855 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q277 q838) q848 q854 :); have q861 := (fun (q830 : ¬Tropic.Cmp q8 q43 q18 q4) => have q831 := (Tropic.X.D.small q8 true q18 true q4 q184
     (Tropic.X.NF.atom q8 q4) q830 :); have q857 := (Tropic.X.D.plus q8 true q18 q195 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q281 q184) q281 (Tropic.X.D.negate _ _ _ _ _ q831 q190) q855 q856 :);
     have q858 := (Tropic.X.D.doneNeg _ _ _ _ _ q857 (Tropic.X.NF.atom q8 q18) q269 :); have q859 := (Tropic.Step.prod_sign q8 q4 q18 q213 (@Eq.refl (Hy ℝ) q213) false true (And.left (htail_bounds sd a)) q858 :);
     (Tropic.Step.prod_nz q8 q4 q18 q213 (@Eq.refl (Hy ℝ) q213) q409 q554 (Tropic.Step.sign_zero _ _ q215 q859) :) :); have q862 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) (Classical.byContradiction q861) q554 (Tropic.Mag.rootMark q8 q43) :); have q863 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 14 q29 33 rfl rfl) q824 q401 (Tropic.Mag.rootMark q8 q43) :); have q864 := (Tropic.Mag.plus _ _ _ _ q829 _ (Tropic.Mag.plus _ _ _ _ q862 _ q863) :); have q865 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q771 q828 _ q864 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q865 :) :);
     have q879 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q823 q866) q878 :); have q921 := (fun (q612 : ¬Tropic.Cmp q8 q43 q17 q41) => have q894 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q885 q612) q893 :); have q906 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q784 q802 q809) (Tropic.X.D.plus _ _ _ _ _ _ q879 q894 q901) q905 :);
     have q912 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q682 q716 q721) q906 q911 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q14 (Tropic.X.D.doneNeg _ _ _ _ _ q912 q917 q919) :) :);
     have q923 := (fun (q611 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q921) q401 (Tropic.Step.prod_right _ q18 _ q41 rfl q611) :); have q924 := (Tropic.Step.prod_nz q8 q4 q27 q28 (@Eq.refl
     (Hy ℝ) q28) q409 q923 :); have q927 := (Tropic.Mag.ofUnit _ _ q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _
     (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28) q924)) :); have q928 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q27 _
     (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q41 _ (@Tropic.spot_intro q8 q42 28 q41 33 (@Eq.refl (Hy ℝ) q41) rfl) (@Eq.refl (Hy ℝ) q41) (@Tropic.Step.cmp_link q8 q43 q17 q41 (Classical.byContradiction q921) q401))) 2 :);
     have q929 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q927 2) _ q928 :); have q930 := (Tropic.Mag.strong _ _ q43 _ _ _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q610 q924 :);
     have q936 := (Tropic.Mag.weak q8 q42 q43 q43 q17 (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q41 (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl)
     (Classical.byContradiction q921) q401 (Tropic.Mag.rootMark q8 q43) :); have q937 := (Tropic.Mag.times q8 q42 q43 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) q936 2 :);
     have q941 := (fun (q932 : Tropic.Cmp q8 q43 q3 q5) => have q935 := (Tropic.Mag.weak q8 q42 q43 q43 q3 (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 33 8))
     (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q932 q934 (Tropic.Mag.rootMark q8 q43) :); have q938 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q19 _
     (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) (@Tropic.Step.promo_cmp q8 q19 q3 _ q556) (@Tropic.Step.prod_nz q8 q18 q18 q19 (Tropic.Op.powTwo q8 q18) q554 q554)
     (Tropic.Mag.rootMark q8 q43)) _ q930) _ (Tropic.Mag.plus _ _ _ _ q937 _ q935) :); have q939 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q926 _ q929) _ q938 :); have q940 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q610 q924 _ q939 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q940 :) :);
     have q942 := (Tropic.X.D.small q8 true q3 true q5 q733 q56 q941 :); have q950 := (fun (q931 : ¬Tropic.Promo q8 true q3 q17) => have q947 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q917 q931) q946 :);
     have q948 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q942 q918) q947 q944 :); have q949 := (Tropic.X.D.doneNeg _ _ _ _ _ q948 (Tropic.X.NF.atom q8 q3) q692 :); (Tropic.Step.promo_sign _ _ _ _ q556 q949 :) :);
     have q951 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q950) :); have q952 := (Tropic.Mag.weak q8 q42 q43 q43 q3 (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) q17 (Tropic.Pack.spot
     (Nat.pow 33 3)) (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q951 q934 (Tropic.Mag.rootMark q8 q43) :); have q953 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q41 _ (@Tropic.spot_intro q8 q42 28 q41 33 (@Eq.refl (Hy ℝ) q41) rfl) (Classical.byContradiction q921) q401 (Tropic.Mag.rootMark q8 q43)) 2) _ q952 :); have q954 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q57 q401 (Tropic.Mag.rootMark q8 q43)) _
     (@Tropic.Mag.weak q8 q42 q43 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q3 _ (@Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) (@Tropic.Step.promo_cmp q8 q19 q3 _ q556) (@Tropic.Step.prod_nz q8 q18 q18 q19
     (Tropic.Op.powTwo q8 q18) q554 q554) (Tropic.Mag.rootMark q8 q43))) _ (Tropic.Mag.plus _ _ _ _ q930 _ q953) :); have q955 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q926 _ q929) _ q954 :);
     have q956 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q610 q924 _ q955 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q956 :) :); have q958 := (Tropic.X.D.lack q8 q4 false a q110 (Tropic.X.NF.atom q8 a) q957 :); have q1087 := (fun (q959 : Tropic.Promo q8 true q4 sd) => have q968 := (Tropic.Step.cmp_link _ q43 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q959) q409 :); have q969 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (Walk.bound w) q968 q509 :);
     have q970 := (Tropic.Mag.plus _ _ _ _ q507 _ (Tropic.Mag.plus _ _ _ _ q510 _ q969) :); have q971 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q959) q409 q418 :); have q996 := (fun (q960 : Tropic.Cmp q8 q43 q17 q28) => have q965 := (fun (q963 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ _ _ _ q960 q401
     (Tropic.Step.prod_right _ q4 _ q28 rfl q963) :); have q972 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _
     (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28) (@Tropic.Step.cmp_link q8 q43 q17 q28 q960 q401))) _ q971 :); have q976 := (fun
     (q966 : Tropic.Promo q8 true q27 q16) => have q967 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q966) q965 :); have q973 := (Tropic.Mag.plus _ _ _ _ q972 _ (@Tropic.Mag.plus q8 q42 q417 _
     (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) q960 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q27 _
     (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q966) q965 q418)) :); have q974 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q967 _ (Tropic.Mag.plus _ _ _ _ q970 _ q973) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q974) :) :); have q977 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q976) q430 :); have q982 := (fun
     (q962 : ¬Tropic.Cmp q8 q43 q27 q21) => have q978 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q962) q453 :); have q979 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q977 q577 q582)
     (Tropic.X.D.plus _ _ _ _ _ _ q978 q584 q480) q590 :); have q980 := (Tropic.Step.prod_sign q8 q18 q27 q41 (@Eq.refl (Hy ℝ) q41) false true (And.left (htail_bounds q15 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q979 q436 q593) :);
     (Tropic.Step.prod_nz _ q18 _ _ rfl q554 q965 (Tropic.Step.sign_zero _ _ q564 q980) :) :); have q983 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q982) q965 :); have q984 := (Tropic.Step.of_zero _ q372 true
     (Tropic.Op.maxComp q8 q16 q365 q983) :); have q985 := (Tropic.X.D.good q8 true q21 true q372 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q984 :);
     have q989 := (fun (q961 : ¬Tropic.Promo q8 false q21 q16) => have q986 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q961) q363)
     (Tropic.X.D.negate _ _ _ _ _ q985 q375) q382 :); have q987 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365) (Tropic.X.D.doneNeg _ _ _ _ _ q986 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q982) q965 q987 :) :); have q990 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q989) :); have q991 := (Tropic.Mag.plus _ _ _ _ q969 _ (@Tropic.Mag.ofUnit q8 q42 q417 _
     (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28)
     (@Tropic.Step.cmp_link q8 q43 q17 q28 q960 q401))) :); have q992 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q507 _ q510) _ q991 :); have q993 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q971 _
     (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q990 q983 q418)) _ (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) q960 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q21 _
     (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q982) q965 q418)) :); have q994 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q990 q983) _ (Tropic.Mag.plus _ _ _ _ q992 _ q993) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q47 q994) :) :); have q1032 := (fun (q999 : Tropic.Cmp q8 q43 q17 q25) => have q1004 := (fun (q1002 : Tropic.Good q8 false false q24) => Tropic.Step.cmp_link _ _ _ _ q999 q401
     (Tropic.Step.prod_right _ q4 _ q25 rfl q1002) :); have q1007 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q8 q43 q17 q25 q999 q401))) _ q971 :); have q1011 := (fun
     (q1005 : Tropic.Promo q8 true q24 q16) => have q1006 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1005) q1004 :); have q1008 := (Tropic.Mag.plus _ _ _ _ q1007 _ (@Tropic.Mag.plus q8 q42 q417 _
     (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) q999 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1005) q1004 q418)) :); have q1009 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q1006 _ (Tropic.Mag.plus _ _ _ _ q970 _ q1008) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1009) :) :); have q1012 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q1011) q430 :); have q1018 := (fun
     (q1001 : ¬Tropic.Cmp q8 q43 q24 q21) => have q1013 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q1001) q453 :); have q1014 := (Tropic.X.D.plus _ _ _ _ _ _ q1013
     (Tropic.X.D.plus _ _ _ _ _ _ q469 q466 q474) q480 :); have q1015 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1012 q437 q444) q1014 q491 :); have q1016 := (Tropic.Step.prod_sign q8 q18 q24 q29 (@Eq.refl
     (Hy ℝ) q29) false true (And.left (htail_bounds q15 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q1015 q276 q495) :); (Tropic.Step.prod_nz _ q18 _ _ rfl q554 q1004 (Tropic.Step.sign_zero _ _ q743 q1016) :) :);
     have q1019 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1018) q1004 :); have q1020 := (Tropic.Step.of_zero _ q372 true (Tropic.Op.maxComp q8 q16 q365 q1019) :); have q1021 := (Tropic.X.D.good q8 true q21 true q372
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q1020 :); have q1025 := (fun (q1000 : ¬Tropic.Promo q8 false q21 q16) => have q1022 := (Tropic.X.D.plus _ _ _ _ _ _
     (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q1000) q363) (Tropic.X.D.negate _ _ _ _ _ q1021 q375) q382 :); have q1023 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1022 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1018) q1004 q1023 :) :); have q1026 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1025) :);
     have q1027 := (Tropic.Mag.plus _ _ _ _ q969 _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _
     (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q8 q43 q17 q25 q999 q401))) :); have q1028 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q507 _ q510) _ q1027 :);
     have q1029 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q971 _ (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q1026 q1019 q418)) _
     (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) q999 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q1018) q1004 q418)) :); have q1030 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q1026 q1019) _ (Tropic.Mag.plus _ _ _ _ q1028 _ q1029)
     (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1030) :) :); have q1033 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q736 q1032) q783 :);
     have q1034 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q793 q996) q801 :); have q1057 := (fun (q1035 : Tropic.Cmp q8 q43 q17 q29) => have q1038 := (fun (q1036 : Tropic.Good q8 false false q24) =>
     Tropic.Step.cmp_link _ _ _ _ q1035 q401 (Tropic.Step.prod_right _ q18 _ q29 rfl q1036) :); have q1039 := (Tropic.Step.prod_nz q8 q4 q24 q25 (@Eq.refl (Hy ℝ) q25) q409 q1038 :); have q1040 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _
     (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) q1039))) _ (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q29 _ (Tropic.spot_intro q8 q42 14 q29 33 rfl rfl) (@Eq.refl (Hy ℝ) q29) (@Tropic.Step.cmp_link q8 q43 q17 q29 q1035 q401))) :); have q1045 := (fun (q1043 : Tropic.Cmp q8 q43 q18 q27) =>
     Tropic.Step.cmp_link _ _ _ _ q1043 q554 (Tropic.Op.maxComp q8 q22 q26 q1038) :); have q1046 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q436 q1045) q847 :); have q1047 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q277 q838) q1046 q854 :); have q1052 := (fun (q1041 : ¬Tropic.Cmp q8 q43 q18 q4) => have q1042 := (Tropic.X.D.small q8 true q18 true q4 q184 (Tropic.X.NF.atom q8 q4) q1041 :);
     have q1048 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1042 q190) q1047 q856 :); have q1049 := (Tropic.X.D.doneNeg _ _ _ _ _ q1048 (Tropic.X.NF.atom q8 q18) q269 :); have q1050 := (Tropic.Step.prod_sign q8 q4 q18 q213
     (@Eq.refl (Hy ℝ) q213) false true (And.left (htail_bounds sd a)) q1049 :); (Tropic.Step.prod_nz q8 q4 q18 q213 (@Eq.refl (Hy ℝ) q213) q409 q554 (Tropic.Step.sign_zero _ _ q215 q1050) :) :); have q1053 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) (Classical.byContradiction q1052) q554 (Tropic.Mag.rootMark q8 q43) :); have q1054 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 14 q29 33 rfl rfl) q1035 q401 (Tropic.Mag.rootMark q8 q43) :); have q1055 := (Tropic.Mag.plus _ _ _ _ q1040 _ (Tropic.Mag.plus _ _ _ _ q1053 _ q1054) :);
     have q1056 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1032 q1039 _ q1055 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1056 :) :); have q1058 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q823 q1057) q878 :); have q1063 := (fun (q998 : ¬Tropic.Cmp q8 q43 q17 q41) =>
     have q1059 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q885 q998) q893 :); have q1060 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1033 q1034 q809)
     (Tropic.X.D.plus _ _ _ _ _ _ q1058 q1059 q901) q905 :); have q1061 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q682 q716 q721) q1060 q911 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q14
     (Tropic.X.D.doneNeg _ _ _ _ _ q1061 q917 q919) :) :); have q1065 := (fun (q997 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1063) q401 (Tropic.Step.prod_right _ q18 _ q41 rfl q997) :);
     have q1066 := (Tropic.Step.prod_nz q8 q4 q27 q28 (@Eq.refl (Hy ℝ) q28) q409 q1065 :); have q1067 := (Tropic.Mag.ofUnit _ _ q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28) q1066)) :); have q1068 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (@Eq.refl (Hy ℝ) q41)
     (@Tropic.Step.cmp_link q8 q43 q17 q41 (Classical.byContradiction q1063) q401))) 2 :); have q1069 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1067 2) _ q1068 :); have q1070 := (Tropic.Mag.strong _ _ q43 _ _ _
     (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q996 q1066 :); have q1076 := (fun (q1072 : Tropic.Cmp q8 q43 q3 q5) => have q1073 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q43 _
     (@Tropic.Mag.weak q8 q42 q43 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q556) q933 (Tropic.Mag.rootMark q8 q43)) _ q1070) _
     (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.times q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (Classical.byContradiction q1063) q401
     (Tropic.Mag.rootMark q8 q43)) 2) _ (@Tropic.Mag.weak q8 q42 q43 q43 q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q1072 q934 (Tropic.Mag.rootMark q8 q43))) :);
     have q1074 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q926 _ q1069) _ q1073 :); have q1075 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q996 q1066 _ q1074 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1075 :) :); have q1077 := (Tropic.X.D.small q8 true q3 true q5 q733 q56 q1076 :);
     have q1080 := (fun (q1071 : ¬Tropic.Promo q8 true q3 q17) => have q1078 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1077 q918) (@Tropic.X.D.negate q8 _ q3 _ _ (@Tropic.X.D.lack q8 q3 _ q17 _ q917 q1071) q946) q944 :);
     have q1079 := (Tropic.X.D.doneNeg _ _ _ _ _ q1078 (Tropic.X.NF.atom q8 q3) q692 :); (Tropic.Step.promo_sign _ _ _ _ q556 q1079 :) :); have q1081 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1080) :);
     have q1082 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1081 q934 (Tropic.Mag.rootMark q8 q43) :); have q1083 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (Classical.byContradiction q1063) q401
     (Tropic.Mag.rootMark q8 q43)) 2) _ q1082 :); have q1084 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q5 _
     (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q57 q401 (Tropic.Mag.rootMark q8 q43)) _ (@Tropic.Mag.weak q8 q42 q43 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q556) q933 (Tropic.Mag.rootMark q8 q43))) _ (Tropic.Mag.plus _ _ _ _ q1070 _ q1083) :); have q1085 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q926 _ q1069) _ q1084 :);
     have q1086 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q996 q1066 _ q1085 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1086 :) :); have q1088 := (Tropic.X.D.lack q8 q4 true sd q122 (Tropic.X.NF.atom q8 sd) q1087 :); have q1090 := (Tropic.X.D.plus _ _ _ _ _ _ q958 (Tropic.X.D.negate _ _ _ _ _ q1088 q124) q1089 :);
     have q1219 := (fun (q1092 : Tropic.Cmp q8 q43 q4 sd) => have q1101 := (Tropic.Mag.plus _ _ _ _ q507 _ (@Tropic.Mag.plus q8 q42 q417 _ q510 _ (@Tropic.Mag.weak q8 q42 q417 q2 sd _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) q13 _
     (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (Walk.bound w) (@Tropic.Step.cmp_link q8 q43 q4 sd q1092 q409) q509)) :); have q1102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) q1092 q409 q418 :); have q1122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (Walk.bound w)
     (Tropic.Step.cmp_link _ _ _ _ q1092 q409) q509 :); have q1128 := (fun (q1093 : Tropic.Cmp q8 q43 q17 q28) => have q1098 := (fun (q1096 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ _ _ _ q1093 q401
     (Tropic.Step.prod_right _ q4 _ q28 rfl q1096) :); have q1103 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _
     (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28) (@Tropic.Step.cmp_link q8 q43 q17 q28 q1093 q401))) _ q1102 :); have q1107 := (fun
     (q1099 : Tropic.Promo q8 true q27 q16) => have q1100 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1099) q1098 :); have q1104 := (Tropic.Mag.plus _ _ _ _ q1103 _ (@Tropic.Mag.plus q8 q42 q417 _
     (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) q1093 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q27 _
     (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1099) q1098 q418)) :); have q1105 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q1100 _ (Tropic.Mag.plus _ _ _ _ q1101 _ q1104) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1105) :) :); have q1108 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q1107) q430 :); have q1113 := (fun
     (q1095 : ¬Tropic.Cmp q8 q43 q27 q21) => have q1109 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q1095) q453 :); have q1110 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1108 q577 q582)
     (Tropic.X.D.plus _ _ _ _ _ _ q1109 q584 q480) q590 :); have q1111 := (Tropic.Step.prod_sign q8 q18 q27 q41 (@Eq.refl (Hy ℝ) q41) false true (And.left (htail_bounds q15 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q1110 q436 q593) :);
     (Tropic.Step.prod_nz _ q18 _ _ rfl q554 q1098 (Tropic.Step.sign_zero _ _ q564 q1111) :) :); have q1114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1113) q1098 :); have q1115 := (Tropic.Step.of_zero _ q372 true
     (Tropic.Op.maxComp q8 q16 q365 q1114) :); have q1116 := (Tropic.X.D.good q8 true q21 true q372 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q1115 :);
     have q1120 := (fun (q1094 : ¬Tropic.Promo q8 false q21 q16) => have q1117 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q1094) q363)
     (Tropic.X.D.negate _ _ _ _ _ q1116 q375) q382 :); have q1118 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365) (Tropic.X.D.doneNeg _ _ _ _ _ q1117 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1113) q1098 q1118 :) :); have q1121 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1120) :); have q1123 := (Tropic.Mag.plus _ _ _ _ q1122 _ (@Tropic.Mag.ofUnit q8 q42 q417 _
     (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28)
     (@Tropic.Step.cmp_link q8 q43 q17 q28 q1093 q401))) :); have q1124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q507 _ q510) _ q1123 :); have q1125 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q1102 _
     (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q1121 q1114 q418)) _ (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) q1093 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q21 _
     (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q1113) q1098 q418)) :); have q1126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q1121 q1114) _ (Tropic.Mag.plus _ _ _ _ q1124 _ q1125) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q47 q1126) :) :); have q1164 := (fun (q1131 : Tropic.Cmp q8 q43 q17 q25) => have q1136 := (fun (q1134 : Tropic.Good q8 false false q24) => Tropic.Step.cmp_link _ _ _ _ q1131 q401
     (Tropic.Step.prod_right _ q4 _ q25 rfl q1134) :); have q1139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q8 q43 q17 q25 q1131 q401))) _ q1102 :); have q1143 := (fun
     (q1137 : Tropic.Promo q8 true q24 q16) => have q1138 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1137) q1136 :); have q1140 := (Tropic.Mag.plus _ _ _ _ q1139 _ (@Tropic.Mag.plus q8 q42 q417 _
     (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) q1131 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1137) q1136 q418)) :); have q1141 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q1138 _ (Tropic.Mag.plus _ _ _ _ q1101 _ q1140) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1141) :) :); have q1144 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q1143) q430 :); have q1150 := (fun
     (q1133 : ¬Tropic.Cmp q8 q43 q24 q21) => have q1145 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q1133) q453 :); have q1146 := (Tropic.X.D.plus _ _ _ _ _ _ q1145
     (Tropic.X.D.plus _ _ _ _ _ _ q469 q466 q474) q480 :); have q1147 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1144 q437 q444) q1146 q491 :); have q1148 := (Tropic.Step.prod_sign q8 q18 q24 q29 (@Eq.refl
     (Hy ℝ) q29) false true (And.left (htail_bounds q15 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q1147 q276 q495) :); (Tropic.Step.prod_nz _ q18 _ _ rfl q554 q1136 (Tropic.Step.sign_zero _ _ q743 q1148) :) :);
     have q1151 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1150) q1136 :); have q1152 := (Tropic.Step.of_zero _ q372 true (Tropic.Op.maxComp q8 q16 q365 q1151) :); have q1153 := (Tropic.X.D.good q8 true q21 true q372
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q1152 :); have q1157 := (fun (q1132 : ¬Tropic.Promo q8 false q21 q16) => have q1154 := (Tropic.X.D.plus _ _ _ _ _ _
     (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q1132) q363) (Tropic.X.D.negate _ _ _ _ _ q1153 q375) q382 :); have q1155 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1154 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1150) q1136 q1155 :) :); have q1158 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1157) :);
     have q1159 := (Tropic.Mag.plus _ _ _ _ q1122 _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _
     (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q8 q43 q17 q25 q1131 q401))) :); have q1160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q507 _ q510) _ q1159 :);
     have q1161 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q1102 _ (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q1158 q1151 q418)) _
     (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) q1131 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q1150) q1136 q418)) :); have q1162 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q1158 q1151) _ (Tropic.Mag.plus _ _ _ _ q1160 _ q1161)
     (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1162) :) :); have q1165 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q736 q1164) q783 :);
     have q1166 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q793 q1128) q801 :); have q1189 := (fun (q1167 : Tropic.Cmp q8 q43 q17 q29) => have q1170 := (fun (q1168 : Tropic.Good q8 false false q24) =>
     Tropic.Step.cmp_link _ _ _ _ q1167 q401 (Tropic.Step.prod_right _ q18 _ q29 rfl q1168) :); have q1171 := (Tropic.Step.prod_nz q8 q4 q24 q25 (@Eq.refl (Hy ℝ) q25) q409 q1170 :); have q1172 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _
     (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) q1171))) _ (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q29 _ (Tropic.spot_intro q8 q42 14 q29 33 rfl rfl) (@Eq.refl (Hy ℝ) q29) (@Tropic.Step.cmp_link q8 q43 q17 q29 q1167 q401))) :); have q1177 := (fun (q1175 : Tropic.Cmp q8 q43 q18 q27) =>
     Tropic.Step.cmp_link _ _ _ _ q1175 q554 (Tropic.Op.maxComp q8 q22 q26 q1170) :); have q1178 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q436 q1177) q847 :); have q1179 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q277 q838) q1178 q854 :); have q1184 := (fun (q1173 : ¬Tropic.Cmp q8 q43 q18 q4) => have q1174 := (Tropic.X.D.small q8 true q18 true q4 q184 (Tropic.X.NF.atom q8 q4) q1173 :);
     have q1180 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1174 q190) q1179 q856 :); have q1181 := (Tropic.X.D.doneNeg _ _ _ _ _ q1180 (Tropic.X.NF.atom q8 q18) q269 :); have q1182 := (Tropic.Step.prod_sign q8 q4 q18 q213
     (@Eq.refl (Hy ℝ) q213) false true (And.left (htail_bounds sd a)) q1181 :); (Tropic.Step.prod_nz q8 q4 q18 q213 (@Eq.refl (Hy ℝ) q213) q409 q554 (Tropic.Step.sign_zero _ _ q215 q1182) :) :); have q1185 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) (Classical.byContradiction q1184) q554 (Tropic.Mag.rootMark q8 q43) :); have q1186 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 14 q29 33 rfl rfl) q1167 q401 (Tropic.Mag.rootMark q8 q43) :); have q1187 := (Tropic.Mag.plus _ _ _ _ q1172 _ (Tropic.Mag.plus _ _ _ _ q1185 _ q1186) :);
     have q1188 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1164 q1171 _ q1187 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1188 :) :); have q1190 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q823 q1189) q878 :); have q1195 := (fun (q1130 : ¬Tropic.Cmp q8 q43 q17 q41) =>
     have q1191 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q885 q1130) q893 :); have q1192 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1165 q1166 q809)
     (Tropic.X.D.plus _ _ _ _ _ _ q1190 q1191 q901) q905 :); have q1193 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q682 q716 q721) q1192 q911 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q14
     (Tropic.X.D.doneNeg _ _ _ _ _ q1193 q917 q919) :) :); have q1197 := (fun (q1129 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1195) q401 (Tropic.Step.prod_right _ q18 _ q41 rfl q1129) :);
     have q1198 := (Tropic.Step.prod_nz q8 q4 q27 q28 (@Eq.refl (Hy ℝ) q28) q409 q1197 :); have q1199 := (Tropic.Mag.ofUnit _ _ q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28) q1198)) :); have q1200 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (@Eq.refl (Hy ℝ) q41)
     (@Tropic.Step.cmp_link q8 q43 q17 q41 (Classical.byContradiction q1195) q401))) 2 :); have q1201 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1199 2) _ q1200 :); have q1202 := (Tropic.Mag.strong _ _ q43 _ _ _
     (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1128 q1198 :); have q1208 := (fun (q1204 : Tropic.Cmp q8 q43 q3 q5) => have q1205 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q43 _
     (@Tropic.Mag.weak q8 q42 q43 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q556) q933 (Tropic.Mag.rootMark q8 q43)) _ q1202) _
     (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.times q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (Classical.byContradiction q1195) q401
     (Tropic.Mag.rootMark q8 q43)) 2) _ (@Tropic.Mag.weak q8 q42 q43 q43 q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q1204 q934 (Tropic.Mag.rootMark q8 q43))) :);
     have q1206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q926 _ q1201) _ q1205 :); have q1207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1128 q1198 _ q1206 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1207 :) :); have q1209 := (Tropic.X.D.small q8 true q3 true q5 q733 q56 q1208 :);
     have q1212 := (fun (q1203 : ¬Tropic.Promo q8 true q3 q17) => have q1210 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1209 q918) (@Tropic.X.D.negate q8 _ q3 _ _ (@Tropic.X.D.lack q8 q3 _ q17 _ q917 q1203) q946) q944 :);
     have q1211 := (Tropic.X.D.doneNeg _ _ _ _ _ q1210 (Tropic.X.NF.atom q8 q3) q692 :); (Tropic.Step.promo_sign _ _ _ _ q556 q1211 :) :); have q1213 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1212) :);
     have q1214 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1213 q934 (Tropic.Mag.rootMark q8 q43) :); have q1215 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (Classical.byContradiction q1195) q401
     (Tropic.Mag.rootMark q8 q43)) 2) _ q1214 :); have q1216 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q5 _
     (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q57 q401 (Tropic.Mag.rootMark q8 q43)) _ (@Tropic.Mag.weak q8 q42 q43 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q556) q933 (Tropic.Mag.rootMark q8 q43))) _ (Tropic.Mag.plus _ _ _ _ q1202 _ q1215) :); have q1217 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q926 _ q1201) _ q1216 :);
     have q1218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1128 q1198 _ q1217 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1218 :) :); have q1230 := (fun (q1091 : Tropic.Cmp q8 q43 q4 q39) => have q1222 := (Tropic.Op.maxComp q8 sd q131 (Tropic.Step.cmp_link _ _ _ _ q1091 q409) :); have q1223 := (Tropic.X.D.good q8 true q39 true q143
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q138 q122) q141 (Tropic.Step.of_zero _ q143 true q1222) :); have q1226 := (fun (q1220 : ¬Tropic.Promo q8 false q39 sd) => have q1221 := (Tropic.X.D.lack q8 q39 false sd q122
     (Tropic.X.NF.atom q8 sd) q1220 :); have q1224 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1221 q134) (Tropic.X.D.negate _ _ _ _ _ q1223 q147) q151 :); have q1225 := (Tropic.Step.sign_zero _ q39
     (Tropic.Op.maxX q8 sd q131) (Tropic.X.D.doneNeg _ _ _ _ _ q1224 q156 q154) :); (Tropic.Step.cmp_link _ _ _ _ q1091 q409 q1225 :) :); have q1227 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1226) :);
     have q1228 := (Tropic.Step.cmp_link _ q43 _ _ q1227 (Tropic.Step.cmp_link _ _ _ _ q1091 q409) :); have q1229 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q1219 q1228 _ (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q39 _ (@Tropic.spot_intro q8 q42 26 q39 33 rfl rfl) q1091 q409
     (Tropic.Mag.rootMark q8 q43)) _ (@Tropic.Mag.weak q8 q42 q43 q43 q39 _ (@Tropic.spot_intro q8 q42 26 q39 33 rfl rfl) sd _ (Tropic.spot_intro q8 q42 25 sd 33 rfl rfl) q1227 (Tropic.Step.cmp_link _ _ _ _ q1091 q409)
     (Tropic.Mag.rootMark q8 q43))) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1229 :) :); have q1231 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q156 q1230) q168 :);
     have q1362 := (fun (q1234 : Tropic.Promo q8 true q4 a) => have q1243 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1234) q409 :); have q1244 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 10 a 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) m q1243 q509 :); have q1245 := (Tropic.Mag.plus _ _ _ _ q507 _ (Tropic.Mag.plus _ _ _ _ q510 _ q1244) :);
     have q1246 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 10 a 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1234) q409 q418 :); have q1271 := (fun
     (q1235 : Tropic.Cmp q8 q43 q17 q28) => have q1240 := (fun (q1238 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ _ _ _ q1235 q401 (Tropic.Step.prod_right _ q4 _ q28 rfl q1238) :); have q1247 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28)
     (@Tropic.Step.cmp_link q8 q43 q17 q28 q1235 q401))) _ q1246 :); have q1251 := (fun (q1241 : Tropic.Promo q8 true q27 q16) => have q1242 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1241) q1240 :);
     have q1248 := (Tropic.Mag.plus _ _ _ _ q1247 _ (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) q1235 q401 q418) _
     (@Tropic.Mag.weak q8 q42 q417 q43 q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1241) q1240 q418)) :);
     have q1249 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q1242 _
     (Tropic.Mag.plus _ _ _ _ q1245 _ q1248) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1249) :) :); have q1252 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q259 q1251) q430 :); have q1257 := (fun (q1237 : ¬Tropic.Cmp q8 q43 q27 q21) => have q1253 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q1237) q453 :);
     have q1254 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1252 q577 q582) (Tropic.X.D.plus _ _ _ _ _ _ q1253 q584 q480) q590 :); have q1255 := (Tropic.Step.prod_sign q8 q18 q27 q41 (@Eq.refl (Hy ℝ) q41) false true
     (And.left (htail_bounds q15 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q1254 q436 q593) :); (Tropic.Step.prod_nz _ q18 _ _ rfl q554 q1240 (Tropic.Step.sign_zero _ _ q564 q1255) :) :); have q1258 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1257) q1240 :); have q1259 := (Tropic.Step.of_zero _ q372 true (Tropic.Op.maxComp q8 q16 q365 q1258) :); have q1260 := (Tropic.X.D.good q8 true q21 true q372 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q1259 :); have q1264 := (fun (q1236 : ¬Tropic.Promo q8 false q21 q16) => have q1261 := (Tropic.X.D.plus _ _ _ _ _ _
     (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q1236) q363) (Tropic.X.D.negate _ _ _ _ _ q1260 q375) q382 :); have q1262 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1261 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1257) q1240 q1262 :) :); have q1265 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1264) :);
     have q1266 := (Tropic.Mag.plus _ _ _ _ q1244 _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _
     (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28) (@Tropic.Step.cmp_link q8 q43 q17 q28 q1235 q401))) :); have q1267 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q507 _ q510) _ q1266 :);
     have q1268 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q1246 _ (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q1265 q1258 q418)) _
     (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) q1235 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q27 _
     (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q1257) q1240 q418)) :); have q1269 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q1265 q1258) _ (Tropic.Mag.plus _ _ _ _ q1267 _ q1268)
     (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1269) :) :); have q1307 := (fun (q1274 : Tropic.Cmp q8 q43 q17 q25) => have q1279 := (fun
     (q1277 : Tropic.Good q8 false false q24) => Tropic.Step.cmp_link _ _ _ _ q1274 q401 (Tropic.Step.prod_right _ q4 _ q25 rfl q1277) :); have q1282 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q417 _
     (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25)
     (@Tropic.Step.cmp_link q8 q43 q17 q25 q1274 q401))) _ q1246 :); have q1286 := (fun (q1280 : Tropic.Promo q8 true q24 q16) => have q1281 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1280) q1279 :);
     have q1283 := (Tropic.Mag.plus _ _ _ _ q1282 _ (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) q1274 q401 q418) _
     (@Tropic.Mag.weak q8 q42 q417 q43 q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1280) q1279 q418)) :); have q1284 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q1281 _ (Tropic.Mag.plus _ _ _ _ q1245 _ q1283) (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1284) :) :); have q1287 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q1286) q430 :); have q1293 := (fun
     (q1276 : ¬Tropic.Cmp q8 q43 q24 q21) => have q1288 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q300 q1276) q453 :); have q1289 := (Tropic.X.D.plus _ _ _ _ _ _ q1288
     (Tropic.X.D.plus _ _ _ _ _ _ q469 q466 q474) q480 :); have q1290 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1287 q437 q444) q1289 q491 :); have q1291 := (Tropic.Step.prod_sign q8 q18 q24 q29 (@Eq.refl
     (Hy ℝ) q29) false true (And.left (htail_bounds q15 a)) (Tropic.X.D.doneNeg _ _ _ _ _ q1290 q276 q495) :); (Tropic.Step.prod_nz _ q18 _ _ rfl q554 q1279 (Tropic.Step.sign_zero _ _ q743 q1291) :) :);
     have q1294 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1293) q1279 :); have q1295 := (Tropic.Step.of_zero _ q372 true (Tropic.Op.maxComp q8 q16 q365 q1294) :); have q1296 := (Tropic.X.D.good q8 true q21 true q372
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q1295 :); have q1300 := (fun (q1275 : ¬Tropic.Promo q8 false q21 q16) => have q1297 := (Tropic.X.D.plus _ _ _ _ _ _
     (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q1275) q363) (Tropic.X.D.negate _ _ _ _ _ q1296 q375) q382 :); have q1298 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365)
     (Tropic.X.D.doneNeg _ _ _ _ _ q1297 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1293) q1279 q1298 :) :); have q1301 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1300) :);
     have q1302 := (Tropic.Mag.plus _ _ _ _ q1244 _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _
     (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q8 q43 q17 q25 q1274 q401))) :); have q1303 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q507 _ q510) _ q1302 :);
     have q1304 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q417 _ q1246 _ (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q1301 q1294 q418)) _
     (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) q1274 q401 q418) _ (@Tropic.Mag.weak q8 q42 q417 q43 q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q1293) q1279 q418)) :); have q1305 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q1301 q1294) _ (Tropic.Mag.plus _ _ _ _ q1303 _ q1304)
     (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1305) :) :); have q1308 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q736 q1307) q783 :);
     have q1309 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q793 q1271) q801 :); have q1332 := (fun (q1310 : Tropic.Cmp q8 q43 q17 q29) => have q1313 := (fun (q1311 : Tropic.Good q8 false false q24) =>
     Tropic.Step.cmp_link _ _ _ _ q1310 q401 (Tropic.Step.prod_right _ q18 _ q29 rfl q1311) :); have q1314 := (Tropic.Step.prod_nz q8 q4 q24 q25 (@Eq.refl (Hy ℝ) q25) q409 q1313 :); have q1315 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q24 _ (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q25 _
     (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) (@Eq.refl (Hy ℝ) q25) q1314))) _ (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q24 _
     (Tropic.spot_intro q8 q42 9 q24 33 rfl rfl) q29 _ (Tropic.spot_intro q8 q42 14 q29 33 rfl rfl) (@Eq.refl (Hy ℝ) q29) (@Tropic.Step.cmp_link q8 q43 q17 q29 q1310 q401))) :); have q1320 := (fun (q1318 : Tropic.Cmp q8 q43 q18 q27) =>
     Tropic.Step.cmp_link _ _ _ _ q1318 q554 (Tropic.Op.maxComp q8 q22 q26 q1313) :); have q1321 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q436 q1320) q847 :); have q1322 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q277 q838) q1321 q854 :); have q1327 := (fun (q1316 : ¬Tropic.Cmp q8 q43 q18 q4) => have q1317 := (Tropic.X.D.small q8 true q18 true q4 q184 (Tropic.X.NF.atom q8 q4) q1316 :);
     have q1323 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1317 q190) q1322 q856 :); have q1324 := (Tropic.X.D.doneNeg _ _ _ _ _ q1323 (Tropic.X.NF.atom q8 q18) q269 :); have q1325 := (Tropic.Step.prod_sign q8 q4 q18 q213
     (@Eq.refl (Hy ℝ) q213) false true (And.left (htail_bounds sd a)) q1324 :); (Tropic.Step.prod_nz q8 q4 q18 q213 (@Eq.refl (Hy ℝ) q213) q409 q554 (Tropic.Step.sign_zero _ _ q215 q1325) :) :); have q1328 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) (Classical.byContradiction q1327) q554 (Tropic.Mag.rootMark q8 q43) :); have q1329 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 14 q29 33 rfl rfl) q1310 q401 (Tropic.Mag.rootMark q8 q43) :); have q1330 := (Tropic.Mag.plus _ _ _ _ q1315 _ (Tropic.Mag.plus _ _ _ _ q1328 _ q1329) :);
     have q1331 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 11 q25 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1307 q1314 _ q1330 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1331 :) :); have q1333 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q823 q1332) q878 :); have q1338 := (fun (q1273 : ¬Tropic.Cmp q8 q43 q17 q41) =>
     have q1334 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q885 q1273) q893 :); have q1335 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1308 q1309 q809)
     (Tropic.X.D.plus _ _ _ _ _ _ q1333 q1334 q901) q905 :); have q1336 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q682 q716 q721) q1335 q911 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q14
     (Tropic.X.D.doneNeg _ _ _ _ _ q1336 q917 q919) :) :); have q1340 := (fun (q1272 : Tropic.Good q8 false false q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1338) q401 (Tropic.Step.prod_right _ q18 _ q41 rfl q1272) :);
     have q1341 := (Tropic.Step.prod_nz q8 q4 q27 q28 (@Eq.refl (Hy ℝ) q28) q409 q1340 :); have q1342 := (Tropic.Mag.ofUnit _ _ q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q28 _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) (@Eq.refl (Hy ℝ) q28) q1341)) :); have q1343 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q27 _ (@Tropic.spot_intro q8 q42 12 q27 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (@Eq.refl (Hy ℝ) q41)
     (@Tropic.Step.cmp_link q8 q43 q17 q41 (Classical.byContradiction q1338) q401))) 2 :); have q1344 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1342 2) _ q1343 :); have q1345 := (Tropic.Mag.strong _ _ q43 _ _ _
     (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1271 q1341 :); have q1351 := (fun (q1347 : Tropic.Cmp q8 q43 q3 q5) => have q1348 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q43 _
     (@Tropic.Mag.weak q8 q42 q43 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q556) q933 (Tropic.Mag.rootMark q8 q43)) _ q1345) _
     (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.times q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (Classical.byContradiction q1338) q401
     (Tropic.Mag.rootMark q8 q43)) 2) _ (@Tropic.Mag.weak q8 q42 q43 q43 q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q1347 q934 (Tropic.Mag.rootMark q8 q43))) :);
     have q1349 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q926 _ q1344) _ q1348 :); have q1350 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1271 q1341 _ q1349 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1350 :) :); have q1352 := (Tropic.X.D.small q8 true q3 true q5 q733 q56 q1351 :);
     have q1355 := (fun (q1346 : ¬Tropic.Promo q8 true q3 q17) => have q1353 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1352 q918) (@Tropic.X.D.negate q8 _ q3 _ _ (@Tropic.X.D.lack q8 q3 _ q17 _ q917 q1346) q946) q944 :);
     have q1354 := (Tropic.X.D.doneNeg _ _ _ _ _ q1353 (Tropic.X.NF.atom q8 q3) q692 :); (Tropic.Step.promo_sign _ _ _ _ q556 q1354 :) :); have q1356 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1355) :);
     have q1357 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1356 q934 (Tropic.Mag.rootMark q8 q43) :); have q1358 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q41 _ (Tropic.spot_intro q8 q42 28 q41 33 rfl rfl) (Classical.byContradiction q1338) q401
     (Tropic.Mag.rootMark q8 q43)) 2) _ q1357 :); have q1359 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q5 _
     (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q57 q401 (Tropic.Mag.rootMark q8 q43)) _ (@Tropic.Mag.weak q8 q42 q43 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q3 _ (Tropic.spot_intro q8 q42 29 q3 33 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q556) q933 (Tropic.Mag.rootMark q8 q43))) _ (Tropic.Mag.plus _ _ _ _ q1345 _ q1358) :); have q1360 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q926 _ q1344) _ q1359 :);
     have q1361 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 13 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1271 q1341 _ q1360 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ q1361 :) :); have q1363 := (Tropic.X.D.lack q8 q4 true a q110 (Tropic.X.NF.atom q8 a) q1362 :); have q1364 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1363 q112)
     (Tropic.X.D.negate _ _ _ _ _ q1088 q124) q127 :); have q1369 := (fun (q1233 : ¬Tropic.Cmp q8 q43 q4 q40) => have q1365 := (Tropic.X.D.plus _ _ _ _ _ _ q1231 (@Tropic.X.D.plus q8 _ q4 _ _ _ (@Tropic.X.D.negate q8 _ q4 _ _
     (@Tropic.X.D.small q8 _ q4 _ q40 _ q175 q1233) q177) q193 q199) q205 :); have q1366 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1364 q1365 q209) (Tropic.X.NF.atom q8 q4) q211 :);
     have q1367 := (Tropic.Step.sign_zero q8 q4 (And.left (htail_bounds sd a)) q1366 :); have q1368 := (Tropic.Step.prod_left q8 q4 q4 q5 (Tropic.Op.powTwo q8 q4) q1367 :); (Tropic.Step.cmp_link _ _ _ _ q57 q401 q1368 :) :);
     have q1370 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1369) q409 :); have q1372 := (fun (q1232 : Tropic.Cmp q8 q43 q4 q226) => Tropic.Step.cmp_link _ _ _ _ q1232 q409 (Tropic.Op.maxComp q8 a q218 q1370) :);
     have q1373 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q224 q1372) q228 :); have q1381 := (Tropic.X.D.plus _ _ _ _ _ _ q1231 (Tropic.X.D.plus _ _ _ _ _ _ q1373 q193 q1376) q1380 :);
     have q1383 := (Tropic.X.D.plus q8 true q4 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q110 q126) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q125 q203) q195 q1090 q1381 q1382 :);
     have q1384 := (Tropic.X.D.doneNeg _ _ _ _ _ q1383 (Tropic.X.NF.atom q8 q4) q211 :); have q1385 := (Tropic.Step.sign_zero q8 q4 (And.left (htail_bounds sd a)) q1384 :); have q1386 := (Tropic.Step.prod_left q8 q4 q4 q5
     (Tropic.Op.powTwo q8 q4) q1385 :); (Tropic.Step.cmp_link _ _ _ _ q57 q401 q1386 :) :); have q1388 := (Tropic.X.D.lack q8 q19 true q3 q914 (Tropic.X.NF.atom q8 q3) q1387 :); have q1392 := (Tropic.Mag.plus _ _ _ _ q1391 _
     (@Tropic.Mag.ofUnit q8 q42 q641 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _
     (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18) q933))) :); have q1393 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q641 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) (Tropic.Op.powTwo q8 q4) (@Tropic.Step.cmp_link q8 q43 q17 q5 q57 q401))) _ q1392 :); have q1394 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q57 q401 q642 :); have q1398 := (fun (q1389 : Tropic.Promo q8 false q19 q34) => have q1390 := (Tropic.Step.cmp_link _ q43 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q1389) q933 :); have q1395 := (Tropic.Mag.plus _ _ _ _ q1394 _ (@Tropic.Mag.plus q8 q42 q641 _ (@Tropic.Mag.times q8 q42 q641 _ (@Tropic.Mag.weak q8 q42 q641 q43 q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) (Classical.byContradiction q553) q409 q642) 2) _ (@Tropic.Mag.weak q8 q42 q641 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q34 _
     (Tropic.spot_intro q8 q42 19 q34 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1389) q933 q642)) :); have q1396 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 19 q34 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q651 q1390 _ (Tropic.Mag.plus _ _ _ _ q1393 _ q1395) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q648 q1396) :) :);
     have q1400 := (Tropic.X.D.plus q8 true q19 q695 q662 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q695 q662) (Tropic.X.D.negate _ _ _ _ _ q1388 q945) (Tropic.X.D.lack _ _ _ _ _ q661 q1398) q1399 :); have q1406 := (fun
     (q1401 : Tropic.Promo q8 true q19 q36) => have q1402 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1401) q933 :); have q1403 := (Tropic.Mag.plus _ _ _ _ q1394 _ (@Tropic.Mag.plus q8 q42 q641 _
     (@Tropic.Mag.times q8 q42 q641 _ (@Tropic.Mag.weak q8 q42 q641 q43 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) (Classical.byContradiction q553) q409 q642) 2) _
     (@Tropic.Mag.weak q8 q42 q641 q43 q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) q36 _ (Tropic.spot_intro q8 q42 23 q36 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1401) q933 q642)) :); have q1404 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 23 q36 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q686 q1402 _ (Tropic.Mag.plus _ _ _ _ q1393 _ q1403) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q648 q1404) :) :); have q1408 := (Tropic.X.D.negate q8 true q19 q696 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q914 q676) (Tropic.X.D.lack _ _ _ _ _ q694 q1406) q1407 :); have q1429 := (fun
     (q399 : ¬Tropic.Promo q8 true q19 q38) => have q1410 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q705 q399) q1409 :); have q1423 := (Tropic.X.D.plus _ _ _ _ _ _ q1417
     (Tropic.X.D.plus _ _ _ _ _ _ q1408 q1410 q1416) q1422 :); have q1427 := (Tropic.X.D.doneNeg q8 true q19 q816 q701 (Tropic.X.D.plus _ _ _ _ _ _ q1400 q1423 q1425) q702 q1426 :); (Tropic.Step.prod_nz q8 q18 q18 q19
     (Tropic.Op.powTwo q8 q18) q554 q554 (Tropic.Step.sign_zero _ _ q555 q1427) :) :); have q1430 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1429) :); have q1432 := (Tropic.Mag.plus _ _ _ _ q1431 _
     (@Tropic.Mag.ofUnit q8 q42 q59 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _
     (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18) q933))) :); have q1433 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q59 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) (Tropic.Op.powTwo q8 q4) (@Tropic.Step.cmp_link q8 q43 q17 q5 q57 q401))) _ q1432 :); have q1434 := (Tropic.Mag.weak _ _ _ q43 _ _
     (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 24 q38 33 rfl rfl) q1430 q933 (Tropic.Mag.leftMark _ _ _ _ q60) :); have q1435 := (Tropic.Mag.plus _ _ _ _ q1434 _ (@Tropic.Mag.plus q8 q42 q59 _
     (@Tropic.Mag.weak q8 q42 q59 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) q57 q401 (Tropic.Mag.leftMark _ _ _ _ q60)) _ (@Tropic.Mag.times q8 q42 q59 _
     (@Tropic.Mag.weak q8 q42 q59 q43 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) (Classical.byContradiction q553) q409 (Tropic.Mag.leftMark _ _ _ _ q60)) 2)) :);
     have q1436 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 24 q38 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) q398 (Tropic.Step.cmp_link _ q43 _ _ q1430 q933) _ (Tropic.Mag.plus _ _ _ _ q1433 _ q1435)
     (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); have q1437 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q1436 :); (Tropic.Mag.finish _ _ q1437 :) :);
     have q1439 := (Tropic.X.D.small q8 false q17 true q5 q733 q56 q1438 :); have q1442 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q661 q654) (Tropic.X.D.good _ _ q17 _ _ _ q671 q672) q1441 :);
     have q1446 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1439 q918) q1442 q1445 :); have q1447 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q694 q689) q1407 :);
     have q1451 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q705 q708) q1409 :); have q1465 := (fun (q50 : ¬Tropic.Cmp q8 q43 q17 q19) => have q1448 := (Tropic.X.D.small q8 false q17 false q19 q701 q702 q50 :);
     have q1455 := (Tropic.X.D.plus _ _ _ _ _ _ q1447 (Tropic.X.D.plus _ _ _ _ _ _ q1448 q1451 q1450) q1454 :); have q1463 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1446 q1455 q1462) q917 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q52) q14 q1463 :) :); have q1470 := (fun (q1467 : Tropic.Good q8 false false q18) => have q1468 := (Tropic.Step.prod_left q8 q18 q18 q19 (Tropic.Op.powTwo q8 q18) q1467 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1465) q401 q1468 :) :); have q1475 := (fun (q1466 : Tropic.Cmp q8 q43 q18 q4) => have q1471 := (Tropic.Step.prod_nz q8 q4 q4 q5 (Tropic.Op.powTwo q8 q4) (Tropic.Step.cmp_link _ _ _ _ q1466 q1470)
     (Tropic.Step.cmp_link _ _ _ _ q1466 q1470) :); have q1472 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofMul q8 q42 q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q4 _
     (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q5 _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) (Tropic.Op.powTwo q8 q4) q1471))) _ (@Tropic.Mag.ofUnit q8 q42 q43 _ (@Tropic.Mag.ofMul q8 q42 q18 _
     (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18) (@Tropic.Step.cmp_link q8 q43 q17 q19
     (Classical.byContradiction q1465) q401))) :); have q1473 := (Tropic.Mag.plus _ _ _ _ q1472 _ (@Tropic.Mag.plus q8 q42 q43 _ (@Tropic.Mag.times q8 q42 q43 _ (@Tropic.Mag.weak q8 q42 q43 q43 q18 _
     (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q4 _ (Tropic.spot_intro q8 q42 7 q4 33 rfl rfl) q1466 q1470 (Tropic.Mag.rootMark q8 q43)) 2) _ (@Tropic.Mag.weak q8 q42 q43 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q19 _
     (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Classical.byContradiction q1465) q401 (Tropic.Mag.rootMark q8 q43))) :); have q1474 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 8 q5 33 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q1438 q1471 _ q1473 (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q1474 :) :); have q1476 := (Tropic.X.D.small q8 true q18 true q4 q184
     (Tropic.X.NF.atom q8 q4) q1475 :); have q1484 := (fun (q1477 : Tropic.Promo q8 true q18 q16) => have q1478 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q1477) q1470 :);
     have q1479 := (Tropic.Mag.strong _ _ q417 _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) q1478 :);
     have q1480 := (Tropic.Mag.plus _ _ _ _ q507 _ (Tropic.Mag.plus _ _ _ _ q510 _ q1479) :); have q1481 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q18 _
     (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18) (@Tropic.Step.cmp_link q8 q43 q17 q19
     (Classical.byContradiction q1465) q401))) _ (@Tropic.Mag.plus q8 q42 q417 _ (@Tropic.Mag.times q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q16 _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q1477) q1470 q418) 2) _ (@Tropic.Mag.weak q8 q42 q417 q43 q17 _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl)
     (Classical.byContradiction q1465) q401 q418)) :); have q1482 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Walk.first f g v n sd w)) q1478 _ (Tropic.Mag.plus _ _ _ _ q1480 _ q1481) (@Tropic.checked q8 q42 _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1482) :) :);
     have q1485 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q259 q1484) q262 :); have q1486 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1476 q190) (Tropic.X.D.plus _ _ _ _ _ _ q1485 q277 q287) q291 :);
     have q1489 := (fun (q1487 : Tropic.Cmp q8 q43 q18 q309) => Tropic.Step.cmp_link _ _ _ _ q1487 q1470 (Classical.byContradiction q324) :); have q1490 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ true _ true _ _ q319 q1489) q320 :); have q1496 := (fun (q49 : ¬Tropic.Cmp q8 q43 q18 q21) => have q1491 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q8 _ q18 _ _
     (@Tropic.X.D.small q8 _ q18 _ q21 _ q300 q49) q304) (Tropic.X.D.plus _ _ _ _ _ _ q1490 q339 q342) q347 :); have q1492 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1486 q1491 q352) (Tropic.X.NF.atom q8 q18) q269 :);
     have q1493 := (Tropic.Step.sign_zero q8 q18 (And.left (htail_bounds q15 a)) q1492 :); have q1494 := (Tropic.Step.prod_left q8 q18 q18 q19 (Tropic.Op.powTwo q8 q18) q1493 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q1465) q401 q1494 :) :); have q1497 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1496) q1470 :); have q1498 := (Tropic.Step.of_zero _ q372 true (Tropic.Op.maxComp q8 q16 q365 q1497) :);
     have q1499 := (Tropic.X.D.good q8 true q21 true q372 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q256 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q295 q126)) q370 q1498 :); have q1503 := (fun
     (q48 : ¬Tropic.Promo q8 false q21 q16) => have q1500 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.scale q8 _ q21 _ 2 0 q260 _ (@Tropic.X.D.lack q8 q21 _ q16 q260 q259 q48) q363) (Tropic.X.D.negate _ _ _ _ _ q1499 q375) q382 :);
     have q1501 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q8 q16 q365) (Tropic.X.D.doneNeg _ _ _ _ _ q1500 q300 q384) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1496) q1470 q1501 :) :);
     have q1504 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1503) :); have q1505 := (Tropic.Mag.strong _ _ q417 _ _ _ (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q1504 q1497) :); have q1506 := (Tropic.Mag.plus _ _ _ _ q507 _ (Tropic.Mag.plus _ _ _ _ q510 _ q1505) :); have q1507 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 q417 _ (@Tropic.Mag.ofMul q8 q42 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl) (Tropic.Op.powTwo q8 q18)
     (@Tropic.Step.cmp_link q8 q43 q17 q19 (Classical.byContradiction q1465) q401))) _ (@Tropic.Mag.times q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q18 _ (Tropic.spot_intro q8 q42 4 q18 33 rfl rfl) q21 _
     (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) (Classical.byContradiction q1496) q1470 q418) 2) :); have q1508 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 3 q17 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 5 q19 33 rfl rfl)
     (Classical.byContradiction q1465) q401 q418 :); have q1509 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q42 q417 _ (@Tropic.Mag.weak q8 q42 q417 q43 q21 _ (@Tropic.spot_intro q8 q42 6 q21 33 rfl rfl) q16 _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) q1504 q1497 q418) 2) _ q1508 :); have q1510 := (Tropic.Mag.plus _ _ _ _ q1506 _ (Tropic.Mag.plus _ _ _ _ q1507 _ q1509) :); have q1511 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q13 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Walk.first f g v n sd w)) (Tropic.Step.cmp_link _ q43 _ _ q1504 q1497) _ q1510 (@Tropic.checked q8 q42 _ 33 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q1511) :)
   exact Classical.byContradiction q1513)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
