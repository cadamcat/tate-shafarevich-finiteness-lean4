-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Bounce

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

def point (G : Scale) [Deep G] (j : Level) := (bins G).center (hval j)
theorem legal_point : Legal (point G) := by unfold point; exact fun I => plot_fun fun J r x a => Plot.app (Bins.legal_center (bins G) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (courses + 1)) J) ‹Plot x›))
theorem point_m (j) : G.Mod (point G j) := Bins.center_mod ..

abbrev level (w : Samples T) := ifst (isnd (isnd w))
abbrev notch (w : Samples T) := hval (isnd (isnd (isnd w)))

/-- Scalar per layer, at nominal bin center. -/
def pole : z.tray.lab.Ray :=
  ⟨fun w => (z.piece w).obj.const _ (point_m (G:=G) (level w)), by unfold level; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Obj.legal_const J) (Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app
                                                                     (legal_piece z J) ‹Plot x›))) (Plot.app (legal_point J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
                                                                     ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                     (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J) (Transfer.Prog.plot_read
                                                                     ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                     ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                     (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                                                                     (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                     Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))))))
                                                                     (plot_proof fun i => point_m (ifst (isnd (isnd (x i)))))⟩

theorem pole_val (w) :
    z.pole w = (z.piece w).obj.const _ (point_m (G:=G) (level w)) := rfl

set_option maxHeartbeats 4000000 in
theorem pole_near : z.cast full ≈ᵣ[pearl G] z.pole := by
  apply (z.bounce_near (z.trim_near.mono (by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 _ _ _
                                              let q2 := Q 509100000
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := Tropic.Step.one q5
                                              have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 510000000 rfl
                                              let q8 := Q 509300000
                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                                              have q10 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                              let q11 := Scale.R.val (Scale.res G q2)
                                              let q12 := q2 - q11
                                              let q13 := Scale.R.val (Scale.res G q8)
                                              let q14 := q8 - q13
                                              let q15 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                                                                 q8) fun h => Tropic.Step.cost q5 q13))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q2) fun h => Tropic.Step.cost q5 q2))
                                                (Tropic.fork q5 8 (fun h => q14) (Tropic.fork q5 9 (fun h => Q 510000000) fun h => Tropic.Step.cost q5 q8))) }
                                              have q16 := Tropic.spot_intro q5 q15 4 (Tropic.Step.cost q5 q13) 9 rfl rfl
                                              let q17 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q2 q13) (Scale.v G)
                                              have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q17)
                                              have q19 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q18)
                                              have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 9 rfl rfl))) _ q19
                                              have q25 := Tropic.spot_intro q5 q15 9 (Q 510000000) 9 rfl rfl
                                              have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ q25 q9 q10 _ (@Tropic.Mag.weak q5 q15 _ _ _ _ q25 q6 _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl)
                                                (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) (@Tropic.checked q5 q15 _ 9 rfl rfl)
                                              have q27 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 509300000 rfl
                                              have q28 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q8 q6) (@Iff.refl _) (Q_gap q27)
                                              have q29 := Tropic.spot_intro q5 q15 10 (Tropic.Step.cost q5 q8) 9 rfl rfl
                                              have q30 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                                              let q31 := Tropic.Step.two q5
                                              have q32 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q5 q8) (Tropic.Step.cmp_z _ _ _ _ q28) q30
                                              have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q15 _ q8 _ (@Tropic.spot_intro q5 q15 10 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 _ (@Tropic.Mag.rootMark q5 _))) _ q32
                                              have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl))) _ q33
                                              have q37 := fun (q24 : ¬Tropic.Cmp q5 (Scale.v G) q8 q6) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _
                                                (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) q24 q10 _ q34 (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q35) :)
                                              have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q37)
                                              have q39 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q38
                                              have q41 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                (@Q_large _))) q10
                                              have q44 := fun (q23 : Tropic.Promo q5 true q8 q14) => have q40 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) (Tropic.Step.cmp_z _ _ _ _ q28) :);
                                                have q42 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 8 q14 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23)
                                                (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 8 q14 9 rfl rfl) _ _
                                                (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) q39 q40 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :)
                                              have q45 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 8 q14 9 rfl rfl) q44
                                              have q49 := fun (q21 : ¬Tropic.Promo q5 true q8 q13) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) q21 :); have q46 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q8 _
                                                (@Tropic.Lin.radd q5 q15 q14 _ (@Tropic.spot_intro q5 q15 8 q14 9 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) q8 _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl)
                                                (@Tropic.Op.subRow q5 q8 q13))) _ q46 :); (Tropic.Lin.finish q5 q15 true q8 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q47 0
                                                                                             (@Tropic.checked q5 q15 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q8) (@And.left _ _ (@Q_large _))) :)
                                              have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
                                              have q51 := Tropic.Step.cmp_link _ q31 _ _ q50 (Tropic.Step.cmp_z _ _ _ _ q28)
                                              have q52 := Tropic.Mag.weak q5 q15 q17 q31 q13 (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) (Tropic.Step.cost q5 q13) (Tropic.Pack.spot (Nat.pow 9 4)) q16
                                                (Tropic.Step.cost_lb q5 q13) q51 (Tropic.Mag.twoMark q5 q17)
                                              have q53 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) q50 (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q5 q17)
                                              have q54 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q52 _ q53)
                                              have q55 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                              have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) q28 q10 _ q54 q55
                                              have q61 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl)
                                              have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q15 7 _ 9 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q18)
                                              have q65 := fun (q63 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))
                                                (Tropic.Step.of_zero q5 q2 true q63)
                                              have q66 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q2) q65 (Tropic.Mag.twoMark q5 q17)
                                              have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q61) _ (Tropic.Mag.plus _ _ _ _ q62 _ q66)
                                              have q74 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q12 _ (@Tropic.spot_intro q5 q15 0 q12 9 rfl rfl) q11 _
                                                (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q11)))
                                              have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q61) _ (@Tropic.Mag.marked q5 q15 _ q13 _ q16 (@Tropic.Mag.rightMark q5 _ q2 q13 (@Tropic.Mag.rootMark q5 _)))
                                              have q77 := Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q31 q13 _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q5 q13) q51
                                                (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q31 q8 _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 5 q13 9 rfl rfl) q50 (Tropic.Step.cmp_z _ _ _ _ q28)
                                                (@Tropic.Mag.twoMark q5 _)))
                                              have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 9 rfl rfl) q28 q10 _ q77 q55
                                              have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ q61) _ (@Tropic.Mag.marked q5 q15 _ q2 _ (@Tropic.spot_intro q5 q15 7 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q2 q13
                                                (@Tropic.Mag.rootMark q5 _)))
                                              have q91 := fun (q1 : ¬Grow (ruby G) (pearl G) 1) => have q58 := (fun (q57 : Tropic.Cmp q5 q13 q11 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q57) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) (@Scale.R.mod G (Scale.res G q2)) (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.rightMark q5 q17 _ _
                                                (Tropic.Mag.rootMark q5 q17)) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q58 q10 _ q59
                                                (@Tropic.checked q5 q15 _ 9 rfl rfl) :); have q70 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _
                                                (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) q3 q10 _ q67 (@Tropic.checked q5 q15 _ 9 rfl rfl) :); have q69 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q60) q68 :);
                                                (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q70) :); have q72 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12)
                                                (@Iff.refl _) q71 :); have q83 := (fun (q75 : Tropic.Cmp q5 q31 q11 q2) => have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q31 q2 _
                                                (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q2) q65 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q31 q11 _
                                                (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) q75 (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.twoMark q5 _))) :);
                                                have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q58 q10 _ q80 (@Tropic.checked q5 q15 _ 9 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q81) :) :); have q84 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 6 q2 9 rfl rfl) q83 :); have q88 := (fun
                                                (q73 : ¬Tropic.Cmp q5 q31 q11 q12) => have q85 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 0 q12 9 rfl rfl) q73 :); have q86 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q84 (Tropic.Pack.spot (Nat.pow 9 0)) q85 :); (Tropic.Lin.finish q5 q15 false q11 true (Tropic.Pack.spot (Nat.pow 9 2))
                                                (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 2)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 0))))
                                                (Tropic.Lin.plus _ _ _ _ _ q74 _ q86) 0 (@Tropic.checked q5 q15 _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q58) :) :); have q89 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88)
                                                (Tropic.Step.cmp_z _ _ _ _ q58) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q72 q89 _
                                                (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.strong q5 q15 _ q13 q6 _ (Tropic.spot_intro q5 q15 1 q6 9 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q58 q10) _
                                                (@Tropic.Mag.weak q5 q15 _ q31 q11 _ (Tropic.spot_intro q5 q15 2 q11 9 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 0 q12 9 rfl rfl) (Classical.byContradiction q88) (Tropic.Step.cmp_z _ _ _ _ q58)
                                                (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :)
                                              exact Classical.byContradiction q91)))).trans
  have h : (z.bounce z.trim).d2 z.pole ≤ (bins G).ht * (bins G).ht := by
    rw [← mul_one ((bins G).ht * _)]
    (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Flag.d (Sector.see (piece z w) (Bins.trim (bins G) ((X z full).val (ifst w)))) (Obj.const (Sector.obj (piece z w)) (point G (level w)) (point_m (level w))) ^ 2 ≤ Bins.ht (bins G) * Bins.ht
       (bins G) * dim (Sector.obj (piece z w)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
        have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
        have q3 := @instHFiniteProdObj _ _ qi2 q2
        have q4 := @testable_prod _ _ instTestableLevel instTestableJog
        have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
        have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
        have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
        have q8 := @instNonemptyElProdObj _ _ qi4 q7
        have q9 := @Ray.stat_d2 G κ C (Tray.lab (tray z)) (bounce z (trim z)) (pole z)
        have q10 := Stat.mul (@stat_one G κ C (Tray.lab (tray z))) (Bins.ht (bins G) * Bins.ht (bins G))
        have q11 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), Flag.d ((bounce z (trim z)).val w) ((pole z).val w) ^ 2 ≤ Bins.ht (bins G) * Bins.ht (bins G) * dim ((Tray.lab (tray z)).V w)) q0
        exact Stat.le q9 q10 q11)); intro w
    let X := (z.piece w).see ((bins G).trim (z.X full (ifst w)))
    have e : X.Within (point G (level w) - tread) (point G (level w) + tread) := by
      unfold X Bins.trim Sector.see; rw [CutMap.map_clamp]
      exact (bins G).within _ _ _
    unfold Bins.ht
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → point G (level w) - tread ≤ x ∧ x ≤ point G (level w) + tread → (x - point G (level w)) ^ 2 ≤ tread * tread * 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q1 := @Stage.dim G κ C (Sector.obj (piece z w)) X X (stageOf X X)
        have q2 := Stage.Scalar.mul (Stage.scalar_rep _ (@Bins.mh G (bins G))) (Stage.scalar_rep _ (@Bins.mh G (bins G)))
        have q3 := @Stage.Eval.x G κ C (Sector.obj (piece z w)) X X (stageOf X X)
        have q4 := @Stage.Eval.const _ κ C (Sector.obj (piece z w)) X X (stageOf X X) _ (@point_m _ qi1 (level w))
        have q5 := Stage.le (Stage.Eval.d q3 q4) (Stage.Val.mul_l q1 q2)
        have q6 := Stage.usingHyp _ q5 (@Stage.Two.hyp G κ C _ X X _ _ _ (@Stage.Eval.within_iff G κ C _ X X _ X _ q3 _ _)) e
        exact Stage.finish _ q6 (id q0))); intros; (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 _ _ _ qi2 _ _ _ qi3
                                                    let q2 := fixed ℝ
                                                    let q3 := point G (level w)
                                                    let q4 := qi2 - q3
                                                    let q5 := q4 ^ 2
                                                    let q6 := tread * tread
                                                    let q7 := q6 * 1
                                                    have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q9 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                    let q10 := q3 + tread
                                                    let q11 := Q 509200000
                                                    let q12 := q11⁻¹
                                                    let q13 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q3 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                                                    let q14 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q13
                                                    let q15 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q12 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                                                    let q16 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q15
                                                    have q17 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q14 q16
                                                    have q18 := Tropic.X.NF.add q9 q3 q12 q10 q14 q16 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q14 q16) (@Eq.refl (NSA.Obj.El q2) q10) (Tropic.X.NF.atom q9 q3)
                                                      (Tropic.X.NF.atom q9 q12) q17
                                                    have q19 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    let q20 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 1 (@Cash.Proof.eps (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)))
                                                    have q21 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q20
                                                    have q22 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q23 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q20
                                                    let q24 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q15
                                                    have q25 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q20 q24 q16 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q20 q22 q23
                                                    have q26 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q19 q25 q21
                                                    have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 qi2 q10) (Tropic.X.NF.atom q9 qi2) q18 q26
                                                    have q28 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                                                    have q29 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q3 _ _ _ 1 1 q28
                                                    have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                    have q31 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q13
                                                    have q32 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) qi2 _ _ _ 1 q31
                                                    have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                                                    have q34 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q15
                                                    have q35 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q3 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q15 q15 1 q34
                                                    have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
                                                    let q37 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 1 q13
                                                    let q38 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q37
                                                    let q39 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q3 1 q15
                                                    let q40 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q39
                                                    have q41 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q38 q40
                                                    have q42 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q33 q36 q41
                                                    let q43 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q3 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                                                    let q44 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q43
                                                    have q45 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 q38)
                                                    have q46 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q30 q42 q45
                                                    have q47 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q13
                                                    have q48 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) qi2 _ _ _ 1 q47
                                                    have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q48 rfl
                                                    have q50 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) qi2 _ _ _ 1 1 q28
                                                    have q51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                                                    have q52 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) qi2 _ _ _ 1 q34
                                                    have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q52 (@Eq.refl Bool true)
                                                    let q54 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 2 (@Cash.Proof.eps (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)))
                                                    let q55 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 1 q15
                                                    let q56 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q55
                                                    have q57 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q54 q56
                                                    have q58 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q51 q53 q57
                                                    let q59 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q54 q56
                                                    have q60 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q38 q59
                                                    have q61 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q49 q58 q60
                                                    have q62 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q59
                                                    have q63 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q37 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    let q64 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q37
                                                    have q65 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 q64
                                                    have q66 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q63 q65
                                                    have q67 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q59) (@Cash.Proof.node (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9) q40 q64)
                                                    have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q62 q66 q67
                                                    have q69 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q46 q61 q68
                                                    let q70 := Tropic.Op.sub q9 qi2 q10
                                                    let q71 := Tropic.Op.mul q9 q4 q70
                                                    have q72 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q19 q21
                                                    have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 qi2 q3) (Tropic.X.NF.atom q9 qi2) (Tropic.X.NF.atom q9 q3) q72
                                                    have q74 := Tropic.X.NF.mul _ q4 _ q71 _ _ _ (@Eq.refl (NSA.Obj.El q2) q71) q73 q27 q69
                                                    let q76 := Tropic.Op.sub q9 q5 q7
                                                    let q78 := q3 - tread
                                                    have q79 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q14
                                                    have q80 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q14 q24 q16 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q14 q22 q79
                                                    let q81 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q14 q24
                                                    have q82 := Tropic.X.NF.sub q9 q3 q12 q78 q14 q16 q81 (Tropic.Op.subRow q9 q3 q12) (Tropic.X.NF.atom q9 q3) (Tropic.X.NF.atom q9 q12) q80
                                                    have q83 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9)))
                                                      (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q84 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q24
                                                    let q85 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 1 (@Cash.Proof.eps (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)))
                                                    have q86 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q85 q24 q20 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q24 q83 q84
                                                    have q87 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q14 q24
                                                    have q88 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q14 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q85 q24) q20 q24 q81 q86 q87
                                                    have q89 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q78 qi2) q82 (Tropic.X.NF.atom q9 qi2) q88
                                                    have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                    have q91 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                                    let q92 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q37
                                                    have q93 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q92 q40
                                                    have q94 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q91 q36 q93
                                                    let q95 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q43
                                                    have q96 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q95 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 q92)
                                                    have q97 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q90 q94 q96
                                                    have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                    have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q50 rfl
                                                    let q100 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 2 (@Cash.Proof.eps (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)))
                                                    have q101 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q100 q56
                                                    let q102 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q100 q56
                                                    have q103 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q85 q24 q20 q100 q56 q102 q99 q53 q101
                                                    have q104 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q92 q102
                                                    have q105 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q98 q103 q104
                                                    have q106 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q95 q102
                                                    have q107 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q37 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                    let q108 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q37
                                                    have q109 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 q108
                                                    have q110 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q107 q109
                                                    let q111 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q95 q102
                                                    let q112 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 q108
                                                    have q113 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q111 q112
                                                    have q114 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q106 q110 q113
                                                    have q115 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q97 q105 q114
                                                    let q116 := Tropic.Op.sub q9 q78 qi2
                                                    let q117 := Tropic.Op.mul q9 q4 q116
                                                    have q118 := Tropic.X.NF.mul _ _ _ q117 _ _ _ rfl q73 q89 q115
                                                    have q119 := @Iff.mp _ (Tropic.Good q9 true true q116) (Tropic.Op.leSub q9 q78 qi2) (@And.left _ _ qi3)
                                                    have q122 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q15
                                                    have q123 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q3 _ _ _ 1 q122
                                                    have q124 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 (@Eq.refl Bool true)
                                                    have q125 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 q15 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q15 1 q122
                                                    have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q125 (@Eq.refl Bool true)
                                                    have q127 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q12 _ _ _ 1 1 q28
                                                    have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q127 rfl
                                                    let q129 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q12 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                                                    let q130 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q129
                                                    have q131 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q56 q130
                                                    have q132 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q126 q128 q131
                                                    have q133 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q130 q56)
                                                    have q134 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q124 q132 q133
                                                    let q135 := Tropic.Op.mul q9 q12 q116
                                                    have q136 := Tropic.X.NF.mul _ q12 _ q135 _ _ _ rfl (Tropic.X.NF.atom q9 q12) q89 q134
                                                    have q139 := fun (q137 : ¬Tropic.Good q9 true false q12) => @Iff.mp (0 < q11) (¬Tropic.Good q9 true true q11) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q11) (@And.left _ _ (@Q_large _))
                                                      (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q11 q12 rfl _ _) (@Tropic.Step.sign_cover q9 q12 q137))
                                                    have q140 := Tropic.Step.prod_sign _ _ _ q135 rfl _ _ (Classical.byContradiction q139) q119
                                                    have q141 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q142 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                                                    have q143 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q144 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    let q145 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q129
                                                    let q146 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q55
                                                    have q147 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q130 q56 q145 q146 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q143 q144 q142
                                                    have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q147 q141 q142
                                                    have q149 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q76 true _ _ q136 q140) q148
                                                    have q150 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q100 q145
                                                    let q151 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q100 q145
                                                    have q152 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q151
                                                    have q153 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q150 q144 q152
                                                    have q154 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q95 q151
                                                    have q155 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q153 q154
                                                    have q156 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q108
                                                    let q157 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q39
                                                    have q158 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 q108 q157 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q108 q141 q156
                                                    let q159 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q95 q151
                                                    have q160 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q159 q108
                                                    have q161 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q155 q158 q160
                                                    have q162 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q38
                                                    let q163 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q13
                                                    have q164 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q163 q20 q163 q44 q38 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q38) q30 q33 q162
                                                    have q165 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q38 q54
                                                    have q166 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q163 q20 q20 q38 q54 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q54 q38) q49 q51 q165
                                                    have q167 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q54
                                                    let q168 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q54
                                                    have q169 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q168 q64
                                                    have q170 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q167 q63 q169
                                                    have q171 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q164 q166 q170
                                                    let q172 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q163 q20
                                                    have q173 := Tropic.X.NF.mul q9 q4 q4 q5 q172 q172 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q168 q64) (Tropic.Op.powTwo q9 q4) q73 q73 q171
                                                    have q174 := Tropic.Op.flipMul q9 q6 (Tropic.Step.one q9) q7 rfl
                                                    have q175 := Tropic.Op.scaleMul _ _ _ _ _ _ q174 (Tropic.Op.oneRow q9)
                                                    have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
                                                    have q177 := Tropic.X.NF.mul q9 q12 q12 q6 q16 q16 q145 (@Eq.refl (NSA.Obj.El q2) q6) (Tropic.X.NF.atom q9 q12) (Tropic.X.NF.atom q9 q12) q176
                                                    have q178 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q129
                                                    have q179 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 (@Eq.refl Bool true)
                                                    have q180 := Tropic.X.NF.scale q9 q6 q7 q145 q145 0 1 0 0 (@Eq.refl Bool true) q175 q177 q179
                                                    have q181 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q54
                                                    have q182 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q143 q181
                                                    let q183 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q54 q130
                                                    have q184 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q183 q145 q54 q168 q182 q167
                                                    have q185 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q184 q169
                                                    have q186 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q5 q7) q173 q180 q185
                                                    have q187 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q188 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 2 (@Cash.Proof.eps (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q189 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q190 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q100 q145 q54 q130 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q188 q189 q142
                                                    have q191 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q95 q151 q44 q183 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q187 q190 q142
                                                    have q192 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q37 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    have q193 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q159 q108 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q183) q64 (@Cash.Proof.z (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q191 q192 q142
                                                    have q197 := @Iff.mp _ (Tropic.Good q9 true true q70) (Tropic.Op.leSub q9 qi2 q10) (@And.right _ _ qi3)
                                                    have q200 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q37 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                    have q201 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q40 q64 q157 q108 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q141 q200 q142
                                                    have q202 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q203 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) qi2 2 (@Cash.Proof.eps (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q203 q144 q142
                                                    let q205 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q100 q146
                                                    have q206 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q44 q59 q95 q205 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q202 q204 q142
                                                    have q207 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q206 q201 q142
                                                    let q209 := Tropic.Op.mul q9 q12 q70
                                                    have q210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q123 rfl
                                                    have q211 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
                                                    have q212 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q146 q130
                                                    let q213 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q130 q146
                                                    have q214 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q20 q24 q16 q146 q130 q213 q211 q128 q212
                                                    have q215 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q157 q213
                                                    have q216 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q210 q214 q215
                                                    have q217 := Tropic.X.NF.mul _ q12 _ q209 _ _ _ (@Eq.refl (NSA.Obj.El q2) q209) (Tropic.X.NF.atom q9 q12) q27 q216
                                                    have q218 := Tropic.Step.prod_sign _ _ _ q209 rfl _ _ (Classical.byContradiction q139) q197
                                                    have q219 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q220 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q130 q146 q145 q56 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q143 q219 q142
                                                    have q221 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    let q222 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q145 q56
                                                    have q223 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q213 q157 q222 q40 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q220 q221 q142
                                                    have q224 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q76 true _ _ q217 q218) q223
                                                    have q225 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q150 q219 q152
                                                    have q226 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q95 q205 q222 q151 q159 q225 q154
                                                    have q227 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q221 q156
                                                    have q228 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q95 q205) (@Cash.Proof.node (NSA.Obj.El q2)
                                                      (Tropic.X.NF.setup q9) q157 q108) q222 q40 q159 q108 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q159 q108) q226 q227 q160
                                                    have q231 := fun (q1 : ¬q5 ≤ q7) => have q196 := (fun (q77 : ¬Tropic.Good q9 true false q4) => have q120 := (Tropic.Step.prod_sign _ q4 _ q117 (@Eq.refl (NSA.Obj.El q2) q117) true _
                                                      (Tropic.Step.sign_cover _ _ q77) q119 :); have q121 := (Tropic.X.D.good q9 true q76 false q117 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q111 q112) q118 q120 :);
                                                      have q194 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q121 q149 q161) q186 q193 :); have q195 := (@Iff.mpr _ (Tropic.Good q9 true true q76)
                                                      (Tropic.Op.leSub q9 q5 q7) q194 :); (q1 q195 :) :); have q198 := (Tropic.Step.prod_sign _ _ _ q71 (@Eq.refl (NSA.Obj.El q2) q71) _ _ (Classical.byContradiction q196) q197 :);
                                                      have q199 := (fun (q75 : Tropic.Promo q9 true q76 q71) => Tropic.Step.promo_sign _ _ _ _ q75 q198 :); have q208 := (Tropic.X.D.negate _ _ _ _ _
                                                      (Tropic.X.D.lack _ _ _ _ _ q74 q199) q207 :); have q229 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q208 q224 q228) q186 q193 :); have q230 := (@Iff.mpr _
                                                      (Tropic.Good q9 true true q76) (Tropic.Op.leSub q9 q5 q7) q229 :); (q1 q230 :)
                                                    exact Classical.byContradiction q231)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := Q 509100000
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Tropic.Step.one q13
   have q15 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 510000000 rfl
   let q16 := Q 509200000
   have q17 := @Iff.mp _ (¬Tropic.Cmp q13 q16 (Q 510000000) q14) (@Iff.refl _) (Q_gap q15)
   have q18 := Tropic.Step.cmp_link q13 (Scale.v G) (Q 510000000) q14 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17)
   let q19 := Scale.R.val (Scale.res G q10)
   let q20 := q10 - q19
   let q21 := Tropic.Step.cost q13 q19
   let q22 := Ray.d2 (bounce z (trim z)) (pole z)
   let q23 := Scale.R.val q22
   let q24 := Scale.R.val (Bins.ht (bins G))
   let q25 := q24 * q24
   let q26 := Tropic.Op.sub q13 q23 q25
   let q27 := Scale.R.val (Scale.res G tread)
   let q28 := tread - q27
   let q29 := q16⁻¹
   let q30 := Tropic.Op.sub q13 q24 q27
   let q31 : (Tropic.Basis q13) := { base := 23, env := Tropic.fork q13 7 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q20) fun h => q14) (Tropic.fork q13 2 (fun h => q10) fun h => Q 510000000)) (Tropic.fork q13 5
                                       (Tropic.fork q13 4 (fun h => Tropic.Step.cost q13 q10) fun h => q16) (Tropic.fork q13 6 (fun h => Tropic.Step.cost q13 q16) fun h => q19))) (Tropic.fork q13 11 (Tropic.fork q13 9 (Tropic.fork q13 8
     (fun h => q21) fun h => q26) (Tropic.fork q13 10 (fun h => q25) fun h => q23)) (Tropic.fork q13 13 (Tropic.fork q13 12 (fun h => q28) fun h => q24) (Tropic.fork q13 14 (fun h => q29) (Tropic.fork q13 15 (fun h => q30) fun h =>
     q27)))) }
   have q32 := Tropic.spot_intro q13 q31 3 (Q 510000000) 23 rfl rfl
   let q33 := Tropic.Mag.join q13 (Tropic.Mag.join q13 q16 (Scale.v G)) q10
   have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q33)
   have q35 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rightMark _ _ _ _ q34)
   have q36 := Tropic.checked q13 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 3))))) 23 rfl rfl
   have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ q32 q17 q18 _ q35 q36
   have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl)
   have q39 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q31 4 _ 23 rfl rfl) (@Tropic.Mag.rightMark q13 q33 _ q10 (Tropic.Mag.rootMark q13 q33))
   have q42 := fun (q40 : Tropic.Good q13 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q13 true true q10) (Tropic.Op.ltNot q13 (Tropic.Step.zero q13) q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q13 q10 true q40)
   have q43 := Tropic.spot_intro q13 q31 4 (Tropic.Step.cost q13 q10) 23 rfl rfl
   let q44 := Tropic.Step.two q13
   have q45 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q13 q10) q42 (Tropic.Mag.twoMark q13 q33)
   have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q38) _ (Tropic.Mag.plus _ _ _ _ q39 _ q45)
   have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q31 6 _ 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q34)
   have q49 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 509200000 rfl
   have q50 := @Iff.mp _ (¬Tropic.Cmp q13 q10 q16 q14) (@Iff.refl _) (Q_gap q49)
   have q51 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q13 q31 5 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q13 q31 6 _ 23 rfl rfl) (Tropic.Step.cost_lb q13 q16) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q13 q33)
   have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q38) _ (Tropic.Mag.plus _ _ _ _ q48 _ q51)
   have q53 := Tropic.checked q13 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) 23 rfl rfl
   have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 q16 23 rfl rfl) q50 q18 _ q52 q53
   have q56 := fun (q11 : ¬Tropic.Cmp q13 (Scale.v G) q10 q14) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) q11 q18 _ q46
     (@Tropic.checked q13 q31 _ 23 rfl rfl) :); have q55 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q47) q54 :); (Tropic.Mag.finish _ _ q55 :)
   have q57 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q56)
   have q58 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q20) (@Iff.refl _) q57
   have q62 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q13 q31 _ (@Tropic.Lin.radd q13 q31 q20 _ (Tropic.spot_intro q13 q31 0 q20 23 rfl rfl) q19 _ (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) q10 _
     (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) (@Tropic.Op.subRow q13 q10 q19)))
   have q64 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q38) 3
   have q69 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q72 := fun (q70 : Tropic.Good q13 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q70)
   have q81 := @Iff.mp _ (¬Tropic.Cmp q13 q44 q10 q14) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q82 := Tropic.checked q13 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
   have q86 := Tropic.Mag.marked _ _ _ _ _ q43 (Tropic.Mag.rootMark q13 q10)
   have q92 := @Iff.mp (q23 ≤ Scale.R.val (Bins.ht (bins G) * Bins.ht (bins G))) (Tropic.Good q13 true true q26) (Tropic.Op.leSub q13 q23 q25) (@Iff.mp _ _ (@RTrop.le G q22 _) h)
   have q93 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q13 q31 9 q26 23 rfl rfl) q92
   have q97 := @Ray.d2_nonneg G κ C (Tray.lab (tray z)) (bounce z (trim z)) (pole z)
   have q98 := @Iff.mp _ (Tropic.Good q13 true false q23) (@RTrop.le G 0 q22) q97
   have q107 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q31 5 q16 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 14 q29 23 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q50)
   have q108 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q107)
   have q109 := Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 q16 23 rfl rfl) q50 q18
   have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q108 2) _ q109
   have q113 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q31 12 q28 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 16 q27 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 14 q29 23 rfl rfl) (Tropic.Op.subRow q13 q29 q27)
   have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q31 _ (@Tropic.Lin.radd q13 q31 q30 _ (@Tropic.spot_intro q13 q31 15 q30 23 rfl rfl) q27 _ (@Tropic.spot_intro q13 q31 16 q27 23 rfl rfl) q24 _
     (Tropic.spot_intro q13 q31 13 q24 23 rfl rfl) (@Tropic.Op.subRow q13 q24 q27))) _ q113
   have q115 := @Iff.mp _ (Tropic.Good q13 false false q30) (Tropic.Op.eqSub q13 q24 q27) (@Iff.mp _ _ (@RTrop.eq G _ _) (@ht G qi1))
   have q116 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q13 q31 15 q30 23 rfl rfl) q115
   have q117 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q114) (Tropic.Pack.spot (Nat.pow 23 15)) q116
   have q121 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q38) 2
   have q122 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 q16 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q18
   have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q31 _ _ (Tropic.Mag.negUnit _ _ _ q107)) _ q122
   have q125 := fun (q120 : ¬Tropic.Cmp q13 (Scale.v G) q29 q14) => have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 14 q29 23 rfl rfl) q120 q18 _
     (Tropic.Mag.plus _ _ _ _ q121 _ q123) (@Tropic.checked q13 q31 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q124 :)
   have q126 := Tropic.Op.impApp _ _ (@Scale.res_approx G tread) (Classical.byContradiction q125)
   have q127 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q28) (@Iff.refl _) q126
   have q131 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q38)
   have q167 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) q81 q18
   have q169 := Tropic.checked q13 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q171 := fun (q1 : ¬Ray.Near (pearl G) (bounce z (trim z)) (pole z)) => have q66 := (fun (q65 : ¬Grow (pearl G) 1 q22) => q1 (@Iff.mpr _ _ (@Iff.refl _) q65) :); have q67 := (@Iff.mp _ (Tropic.Cmp q13 q19 q14 q23) (@RTrop.grow G
     (pearl G) 1 q22) (Classical.byContradiction q66) :); have q100 := (fun (q96 : Tropic.Good q13 true true q23) => Tropic.Step.cmp_link _ _ _ _ q67 q18 (Tropic.Step.sign_zero _ _ q98 q96) :); have q102 := (fun
     (q90 : ¬Tropic.Cmp q13 q44 q23 q25) => have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q31 10 q25 23 rfl rfl) q90 :); have q94 := (Tropic.Lin.plus q13 q31 true q23 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 10))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q31 _ q23 _ (@Tropic.Lin.radd q13 q31 q26 _
     (@Tropic.spot_intro q13 q31 9 q26 23 rfl rfl) q25 _ (Tropic.spot_intro q13 q31 10 q25 23 rfl rfl) q23 _ (Tropic.spot_intro q13 q31 11 q23 23 rfl rfl) (@Tropic.Op.subRow q13 q23 q25))) _ q94 :); (Tropic.Lin.finish q13 q31 true q23 true
     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q13 q31 11 q23 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) q95 0 (@Tropic.checked q13 q31 _ 23 rfl rfl) q100 :) :);
     have q103 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) (Tropic.Step.cmp_link _ _ _ _ q67 q18) :); have q104 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q31 13 q24 23 rfl rfl) _ _
     (Tropic.spot_intro q13 q31 13 q24 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 10 q25 23 rfl rfl) rfl q103 :); have q105 := (Tropic.Mag.ofUnit _ _ q10 _ q104 :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q13 q31 11 q23 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 10 q25 23 rfl rfl) (Classical.byContradiction q102) (Tropic.Step.cmp_link _ _ _ _ q67 q18) (Tropic.Mag.twoMark q13 q10) :); have q130 := (fun
     (q128 : Tropic.Good q13 false false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102) (Tropic.Step.cmp_link _ _ _ _ q67 q18) (Tropic.Step.prod_left q13 q24 q24 q25 rfl q128) :);
     have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 11 q23 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 10 q25 23 rfl rfl) (Classical.byContradiction q102) (Tropic.Step.cmp_link _ _ _ _ q67 q18) (Tropic.Mag.twoMark q13
     (Scale.v G)) :); have q159 := (fun (q60 : Tropic.Promo q13 true q10 q19) => have q77 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q60) q42 :); have q78 := (Tropic.Mag.weak _ _ _ q44 _ _
     (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) (Tropic.Step.cost_lb q13 q19) q77 (Tropic.Mag.rootMark q13 q44) :); have q79 := (Tropic.Mag.weak _ _ _ q44 _ _
     (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) q42 (Tropic.Mag.rootMark q13 q44) :); have q84 := (fun (q68 : Tropic.Cmp q13 q44 q21 q14) =>
     have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) q68 q72 (Tropic.Mag.rootMark q13 q44) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q69 _ q73) (@Tropic.checked q13 q31 _ 23 rfl rfl) :); have q75 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) q74 :);
     have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q38) _ q75 :); have q80 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q78 _ q79) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) q81 q18 _ q80 q82 :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Mag.weak _ _ _ q44 _ _
     (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) (Tropic.Step.cost_ub _ _ q84) q72 (Tropic.Mag.twoMark q13 q10) :); have q132 := (Tropic.Mag.plus _ _ _ _ q131 _ (@Tropic.Mag.plus q13 q31 _ _
     (@Tropic.Mag.weak q13 q31 _ q44 q21 _ (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) q19 _ (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) (Tropic.Step.cost_ub _ _ q84) q72 (@Tropic.Mag.twoMark q13 _)) _ (@Tropic.Mag.weak q13 q31 _ _ q19 _
     (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) q14 _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) (@Scale.R.mod G _) q77 (@Tropic.Mag.rootMark q13 _))) :); have q133 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) _ q132 (@Tropic.checked q13 q31 _ 23 rfl rfl) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _
     (Tropic.spot_intro q13 q31 11 q23 23 rfl rfl) q67 q18 q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ q134 _ (@Tropic.Mag.ofUnit q13 q31 _ _ q104) :); have q142 := (fun (q119 : Tropic.Cmp q13 q44 q24 q28) =>
     have q136 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q13 q31 12 q28 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) q127 (Tropic.Step.cmp_link _ _ _ _ q119 q130) :);
     have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 13 q24 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 12 q28 23 rfl rfl) q119 q130 (Tropic.Mag.twoMark q13 (Scale.v G)) :); have q139 := (Tropic.Mag.plus _ _ _ _ q137 _
     (Tropic.Mag.times _ _ _ _ q138 2) :); have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q131 _ q135) _ (Tropic.Mag.plus _ _ _ _ q136 _ q139) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q31 12 q28 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) q127 (Tropic.Step.cmp_link _ _ _ _ q119 q130) _ q140 (@Tropic.checked q13 q31 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q141 :) :);
     have q143 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q13 q31 12 q28 23 rfl rfl) q142 :); have q146 := (fun (q112 : ¬Tropic.Cmp q13 q44 q24 q29) => have q118 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q13 q31 14 q29 23 rfl rfl) q112 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q143 :);
     (Tropic.Lin.finish q13 q31 false q24 false (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q13 q31 13 q24 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))
     (Tropic.Lin.plus _ _ _ _ _ q117 _ q144) 0 (@Tropic.checked q13 q31 _ 23 rfl rfl) q130 :) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 13 q24 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 14 q29 23 rfl rfl)
     (Classical.byContradiction q146) q130 (Tropic.Mag.twoMark q13 q10) :); have q148 := (Tropic.Mag.plus _ _ _ _ q111 _ (Tropic.Mag.times _ _ _ _ q147 2) :); have q151 := (fun (q63 : Tropic.Cmp q13 q44 q19 q10) =>
     have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) _ (@Tropic.Mag.plus q13 q31 q10 _ (@Tropic.Mag.weak q13 q31 q10 q44 q10 _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q13 q10) q42
     (Tropic.Mag.twoMark q13 q10)) _ (@Tropic.Mag.weak q13 q31 q10 q44 q19 _ (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) q10 _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) q63 q77 (Tropic.Mag.twoMark q13 q10))) :);
     have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) _ q87 (@Tropic.checked q13 q31 _ 23 rfl rfl) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _
     (Tropic.spot_intro q13 q31 11 q23 23 rfl rfl) q67 q18 q88 :); have q106 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q89 _ q105) :); have q149 := (Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.plus _ _ _ _ q110 _ q148) :);
     have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 5 q16 23 rfl rfl) q50 q18 _ q149 (@Tropic.checked q13 q31 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q150 :) :);
     have q152 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) q151 :); have q156 := (fun (q61 : ¬Tropic.Promo q13 false q19 q20) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q13 q31 0 q20 23 rfl rfl) q61 :); have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q152 (Tropic.Pack.spot (Nat.pow 23 0)) q153 :); (Tropic.Lin.finish q13 q31 true q19 true
     (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q154) 0
     (@Tropic.checked q13 q31 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q60) :) :); have q157 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q31 0 q20 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) q58 (Tropic.Step.cmp_link _ q44 _ _ q157 q77) _ (@Tropic.Mag.plus q13 q31 _ _ (@Tropic.Mag.plus q13 q31 _ _ q131 _
     (@Tropic.Mag.scaleLB q13 q31 _ q19 _ (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl))) _ (@Tropic.Mag.plus q13 q31 _ _ (@Tropic.Mag.weak q13 q31 _ q44 q21 _ (Tropic.spot_intro q13 q31 8 q21 23 rfl rfl) q19 _
     (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) (Tropic.Step.cost_ub _ _ q84) q72 (Tropic.Mag.twoMark q13 (Scale.v G))) _ (@Tropic.Mag.weak q13 q31 _ q44 q19 _ (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) q20 _
     (Tropic.spot_intro q13 q31 0 q20 23 rfl rfl) q157 q77 (Tropic.Mag.twoMark q13 (Scale.v G))))) (@Tropic.checked q13 q31 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q158 :) :); have q160 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) q159 :); have q165 := (fun (q59 : ¬Tropic.Promo q13 true q10 q20) => have q161 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q31 0 q20 23 rfl rfl) q59 :);
     have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q31 _ q10 _
     (@Tropic.Lin.radd q13 q31 q20 _ (@Tropic.spot_intro q13 q31 0 q20 23 rfl rfl) q19 _ (@Tropic.spot_intro q13 q31 7 q19 23 rfl rfl) q10 _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) (@Tropic.Op.subRow q13 q10 q19))) _ q162 :);
     (Tropic.Lin.finish q13 q31 true q10 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q163 0
     (@Tropic.checked q13 q31 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 (Tropic.Step.zero q13) q10) (@And.left _ _ (@Q_large _))) :) :); have q166 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q165) :);
     have q168 := (Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q13 q31 2 q10 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 0 q20 23 rfl rfl) q166 q42 (Tropic.Mag.twoMark q13 (Scale.v G)) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q31 0 q20 23 rfl rfl) _ _ (Tropic.spot_intro q13 q31 1 q14 23 rfl rfl) q58 (Tropic.Step.cmp_link _ q44 _ _ q166 q42) _ (Tropic.Mag.plus _ _ _ _ q167 _ q168) q169 :); (Tropic.Mag.finish _ _ q170 :)
   exact Classical.byContradiction q171)

theorem cast_opp (r) : z.cast r + z.cast (oppSet r) ≈ᵣ[pearl G] z.pole := by
  have h : Rect r full (oppSet r) ∅ := by simpa [full] using rect_oppSet r full
  have k := (z.cast_thin h).near
  rw [cast_empty,Ray.plus_zero] at k
  exact k.trans z.pole_near

def jog (k : ℕˢ) := min ((k:ℝˢ) / skips) 1 / K
theorem legal_jog : Legal jog := by unfold jog; (set_option backward.isDefEq.respectTransparency false in
                                                          let q7 : (Hy ℝ) := hnatCast skips
                                                          exact fun (q1 : Probe) => have q28 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ)) (q5 : Plot q4) => have q9 := (fun
                                                            (q6 : NSA.Obj.El q2.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (min (hnatCast (q4 q6) / q7) 1) K :); have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                            (Option Unit))) Transfer.Prog.empty q2 :); have q13 := (fun (q11 : NSA.Obj.El q2.obj) => @instMinHy._proof_1 ℝ Real.instMin (hnatCast (q4 q11) / q7) 1 :); have q16 := (fun
                                                            (q14 : NSA.Obj.El q2.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (q4 q14)) q7 :); have q18 := (fun (q17 : NSA.Obj.El q2.obj) =>
                                                            @hnatCast._proof_1 ℝ Real.instNatCast (q4 q17) :); have q19 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q10 q5) :);
                                                            have q20 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hnatCast (q4 i)) q10 q19 :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q7 q2 :);
                                                            have q22 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q20 q21) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) 1 q2 :);
                                                            have q24 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q10 q22) q23 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q10
                                                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q24) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) K q2 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q9
                                                            (Transfer.Prog.plot_push _ (fun ρ => ℝ) q25 q26) :) :); (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Hy ℝ) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                                                                                       instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i k => min
                                                                                                                       (hnatCast k / q7) 1 / K) q28 :))

theorem jog_range (k) :
    0 ≤ jog k ∧ jog k ≤ K⁻¹ := by unfold jog; (set_option backward.isDefEq.respectTransparency false in
                                               let q2 : (Hy ℝ) := hnatCast k
                                               let q3 := q2 / hnatCast skips
                                               let q4 := min q3 1
                                               let q5 := q4 / K
                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                               let q9 := Q 507000000
                                               let q11 := Tropic.Op.inv q7 q9
                                               have q13 := fun (q10 : ¬Tropic.Good q7 true false q11) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q9) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                 (@Tropic.Step.inv_good q7 q9 q11 rfl _ _) (@Tropic.Step.sign_cover q7 q11 q10))
                                               let q15 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                               have q16 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q15
                                               have q17 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                                               have q18 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q4 _ _ _ 1 q16
                                               have q19 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 (@Eq.refl Bool true)
                                               let q20 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 1 q15
                                               have q21 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q20)
                                               have q22 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q17 q19 q21
                                               let q23 := Tropic.Step.one q7
                                               let q24 := Tropic.Op.sub q7 q23 q4
                                               have q25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
                                               let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                               have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q28 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q27 q25
                                               have q29 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q23 q4) (Tropic.X.NF.one q7) (Tropic.X.NF.atom q7 q4) q28
                                               have q30 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q7 q24 q11)) q29 (Tropic.X.NF.atom q7 q11) q22
                                               have q31 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q7 q24 q11)) false _ (Tropic.Op.minY q7 q3 q23) (Classical.byContradiction q13)
                                               let q32 := Tropic.Op.sub q7 q5 q11
                                               have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                               let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q26
                                               have q35 := Tropic.X.NF.mul q7 q4 q11 q5 q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q20)
                                                 (Tropic.Op.divRow q7 q4 q9) (Tropic.X.NF.atom q7 q4) (Tropic.X.NF.atom q7 q11) q33
                                               have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q37 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q20)
                                               have q38 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q36 q37
                                               have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q5 q11) q35 (Tropic.X.NF.atom q7 q11) q38
                                               have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q42 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                                               have q43 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q20)
                                                 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q20) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z
                                                 (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q40 q41 q42
                                               have q44 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ _ q32 false _ _ q30 q31) q39 q43
                                               have q45 := @Iff.mpr _ (Tropic.Good q7 true true q32) (Tropic.Op.leSub q7 q5 q11) q44
                                               have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               let q51 := Tropic.Op.inv q7 (hnatCast skips)
                                               let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q51 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                               have q53 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q52
                                               have q54 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q2 _ _ _ 1 q53
                                               have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 (@Eq.refl Bool true)
                                               have q56 := Tropic.X.NF.mul _ q2 _ q3 _ _ _ (Tropic.Op.divRow q7 q2 (hnatCast skips)) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q51) q55
                                               have q57 := Tropic.Step.inv_good q7 (hnatCast skips) q51 rfl true false
                                               have q58 := Tropic.Step.prod_sign q7 q2 q51 q3 (Tropic.Op.divRow q7 q2 (hnatCast skips)) false false (trop_hnatCast k) (Iff.mpr q57 (trop_hnatCast (QN 509050000)))
                                               let q59 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 1 q52
                                               let q60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q59
                                               have q61 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q60
                                               have q62 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q7) q60 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q26) q34 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q60 q27 q61
                                               have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q4) q56 (Tropic.X.NF.atom q7 q4) q62
                                               have q64 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q65 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) q60 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q26) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
                                                 (⟨0, 1, 0⟩) q59) q34 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q64 q27 q42
                                               have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q34
                                               have q68 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q59) q34 q60 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q34 q64 q67
                                               have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q79 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q78 q27 q42
                                               have q81 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
                                               have q82 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q27 q81
                                               have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q85 := fun (q1 : ¬(0 ≤ q5 ∧ q5 ≤ K⁻¹)) => have q46 := (fun (q8 : Tropic.Good q7 true false q4) => have q14 := (Tropic.Step.prod_sign q7 q4 q11 q5 (Tropic.Op.divRow q7 q4 q9) false false q8
                                                 (Classical.byContradiction q13) :); (q1 (@And.intro (0 ≤ q5) _ q14 q45) :) :); have q47 := (Tropic.X.D.good q7 true q23 true q4 q34 (Tropic.X.NF.atom q7 q4)
                                                 (Tropic.Step.sign_cover _ _ q46) :); have q49 := (Tropic.X.D.negate q7 true q23 q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q26) q47 q48 :); have q72 := (fun
                                                 (q50 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q4 (Tropic.Op.sub q7 q3 q4)) => have q66 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q63 q50) q65 :);
                                                 have q69 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good q7 true q4 false q3 q60 q56 q58) q66 q68 :); have q70 := (Tropic.X.D.donePos _ _ _ _ q69 (Tropic.X.NF.atom q7 q4) :);
                                                 have q71 := (Tropic.Step.prod_sign q7 q4 q11 q5 (Tropic.Op.divRow q7 q4 q9) false false q70 (Classical.byContradiction q13) :); (q1 (@And.intro (0 ≤ q5) _ q71 q45) :) :); have q75 := (fun
                                                 (q73 : Tropic.Good q7 false false q4) => have q74 := (Tropic.Step.prod_sign q7 q4 q11 q5 (Tropic.Op.divRow q7 q4 q9) false false (Tropic.Step.of_zero q7 q4 false q73)
                                                 (Classical.byContradiction q13) :); (q1 (@And.intro (0 ≤ q5) _ q74 q45) :) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q75 :);
                                                 have q77 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.minComp q7 q3 q23 q76) :); have q80 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q29 q77) q79 :);
                                                 have q84 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q49 q80 q82) (Tropic.X.NF.one q7) q83 :); (Tropic.Step.pos_one _ q84 :)
                                               exact Classical.byContradiction q85)

theorem jog_step (k : Jog) :
    K * jog (hval k + 1) = K * jog (hval k) + (skips:ℝˢ)⁻¹ := by
  have : (hval k : ℝˢ) + 1 ≤ skips := by (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : Fin capture), @LE.le ℝ _ (Nat.cast x3.val + 1) (Nat.cast capture) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q7 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hval k)) 1
                                             have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509050000) q2) => have q22 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin
                                               (q2 (q4.run i))) (q6 : Rep q4.stage k q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                               (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin skips) _ k _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 skips k) _ q9 :);
                                               have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval k) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (@hnatCast._proof_1 ℝ Real.instNatCast (hval k)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval k)) _ (fun i => Nat.cast (q5 i).val)
                                               (@Transfer.Prog.models_empty q4.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q4.stage ℝ 1) :);
                                               have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval k) + 1) _ (fun i => Nat.cast (q5 i).val + 1) (@Transfer.Prog.models_empty q4.stage)
                                               (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q14) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast skips) _ q8 :); have q17 := (Transfer.Prog.models_push _
                                               (fun ρ => ℝ) (fixed ℝ) _ (hnatCast skips) _ (fun i => Nat.cast (q2 (q4.run i))) q15 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (fun
                                               (q19 : ShelfModel.Sample) => q0 (q2 (q4.run q19)) (q5 q19) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q18 q20) :) :); (Transfer.discharge _ _ Jog _ _
                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q22 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                             exact Transfer.doneClose _ _ q26); clear k; intro capture k); exact_mod_cast k.isLt
  unfold jog; push_cast
  rw [min_eq_left ((div_le_one (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Hy ℝ) := hnatCast skips
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Tropic.Step.one q4
                                    let q6 : (Hy ℝ) := hnatCast (hval k) + 1
                                    let q7 := Tropic.Op.sub q4 q6 q2
                                    let q8 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast (hval k)) fun h => q5) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => q7) fun h =>
                                      q2)) }
                                    have q9 := Tropic.spot_intro q4 q8 0 (hnatCast (hval k)) 11 rfl rfl
                                    have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 11 rfl rfl) (@Eq.refl (Hy ℝ) q6)
                                    have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q2)
                                    have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                    have q17 := Tropic.Lin.ofGood _ _ true q5 false _ _ q9 (trop_hnatCast (hval k))
                                    have q18 := @Iff.mp _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q6 q2) this
                                    have q19 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q8 3 q7 11 rfl rfl) q18
                                    have q20 := Tropic.Lin.plus q4 q8 true q5 (Tropic.Pack.spot (Nat.pow 11 0)) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q19
                                    have q22 := fun (q1 : ¬0 < q2) => have q14 := (fun (q13 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q13) :); have q15 := (Tropic.Lin.ofGood q4 q8 true q5 true q2
                                      (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q8 4 q2 11 rfl rfl) (Classical.byContradiction q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q12)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q15 :); (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                      (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 0 (@Tropic.checked q4 q8 _ 11 rfl rfl)
                                                                                                      (Tropic.Step.pos_one q4) :)
                                    exact Classical.byContradiction q22))).mpr this),
      min_eq_left ((div_le_one (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Hy ℝ) := hnatCast skips
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Tropic.Step.one q4
                                    let q6 : (Hy ℝ) := hnatCast (hval k) + 1
                                    let q7 := Tropic.Op.sub q4 q6 q2
                                    let q8 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast (hval k)) fun h => q5) (Tropic.fork q4 2 (fun h => q6) (Tropic.fork q4 3 (fun h => q7) fun h =>
                                      q2)) }
                                    have q9 := Tropic.spot_intro q4 q8 0 (hnatCast (hval k)) 11 rfl rfl
                                    have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 11 rfl rfl) (@Eq.refl (Hy ℝ) q6)
                                    have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 11 rfl rfl) (Tropic.Op.subRow q4 q6 q2)
                                    have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                    have q17 := Tropic.Lin.ofGood _ _ true q5 false _ _ q9 (trop_hnatCast (hval k))
                                    have q18 := @Iff.mp _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q6 q2) this
                                    have q19 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q8 3 q7 11 rfl rfl) q18
                                    have q20 := Tropic.Lin.plus q4 q8 true q5 (Tropic.Pack.spot (Nat.pow 11 0)) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q19
                                    have q22 := fun (q1 : ¬0 < q2) => have q14 := (fun (q13 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q13) :); have q15 := (Tropic.Lin.ofGood q4 q8 true q5 true q2
                                      (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q8 4 q2 11 rfl rfl) (Classical.byContradiction q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q12)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q15 :); (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                      (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 0 (@Tropic.checked q4 q8 _ 11 rfl rfl)
                                                                                                      (Tropic.Step.pos_one q4) :)
                                    exact Classical.byContradiction q22))).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 : (Hy ℝ) := hnatCast skips
                                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                    let q5 := Tropic.Op.sub q4 (hnatCast (hval k)) q2
                                                                                    let q6 := Tropic.Step.one q4
                                                                                    let q7 : (Hy ℝ) := hnatCast (hval k) + 1
                                                                                    let q8 := Tropic.Op.sub q4 q7 q2
                                                                                    let q9 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast
                                                                                                                      (hval k))) (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h => q7) fun h => q8)) }
                                                                                    have q10 := Tropic.spot_intro q4 q9 2 (hnatCast (hval k)) 13 rfl rfl
                                                                                    have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 q7 13 rfl rfl) (@Eq.refl (Hy ℝ) q7)
                                                                                    have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) _ _
                                                                                      (Tropic.spot_intro q4 q9 4 q7 13 rfl rfl) (Tropic.Op.subRow q4 q7 q2)
                                                                                    have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                                                                    have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) _ _ q10 (Tropic.Op.subRow q4
                                                                                      (hnatCast (hval k)) q2)
                                                                                    have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q13
                                                                                    have q20 := @Iff.mp _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 q7 q2) this
                                                                                    have q21 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) q20
                                                                                    have q25 := fun (q1 : ¬hnatCast (hval k) ≤ q2) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                                                                                      (@Tropic.Step.sign_cover q4 q5 q16)) :); have q19 := (Tropic.Lin.ofGood q4 q9 true q6 false q5 (Tropic.Pack.spot (Nat.pow 13 0))
                                                                                      (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) (Classical.byContradiction q18) :); have q22 := (Tropic.Lin.plus q4 q9 true q6 (Tropic.Pack.spot
                                                                                      (Nat.pow 13 0)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                                                                                      (Tropic.Lin.ofZero _ _ true q6 _ q15) _ q22 :);
                                                                                      (Tropic.Lin.finish q4 q9 true q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                         (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                         (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                         (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                         (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q23 0 (@Tropic.checked q4 q9 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                    exact Classical.byContradiction q25)))]
  field_simp [show K ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Q 507000000
                             have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                               (Tropic.Step.of_zero q4 q5 true q2)
                             have q8 := @Iff.mpr _ (¬Tropic.Good q4 false false q5) (Iff.refl (¬K = 0)) q7
                             exact Classical.byContradiction (fun (q1 : ¬K ≠ 0) => q1 q8))]

open Classical in
/-- Scalar shift: jog for plus; `-center - jog` for minus. -/
def offset (G : Scale) [Deep G] (s : Bit) (j k) :=
  if s = plus then jog k else -(point G j + jog k)
theorem legal_offset : Legal (offset G) := by unfold offset; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2)
                                                (legal_auto Bit J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (legal_auto plus J_2)) (Plot.app
                                                (legal_jog J_2) ‹Plot x_2›) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
  (Plot.app (legal_point J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (legal_jog J_2) ‹Plot x_2›)))))
theorem offset_m (s j k) : G.Mod (offset G s j k) := by
  unfold offset; split <;> (first
                            | (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _
                               have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Q 507000000
                               let q6 := Tropic.Step.one q4
                               have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) q6) (@Iff.refl _) (Q_gap q2)
                               have q8 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                               let q9 := K⁻¹
                               let q10 := Tropic.Op.sub q4 (jog k) q9
                               let q11 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => jog k) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h => q9) fun h => q10)) }
                               have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 0 q6 11 rfl rfl)
                               have q13 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q12) 2
                               have q18 := fun (q14 : Tropic.Good q4 false false q5) => have q15 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q9 rfl false false) q14 :); have q16 := (Iff.mp (Tropic.Step.inv_good q4 q5 q9 rfl true true)
                                 (Tropic.Step.of_zero q4 q9 true q15) :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) q16 :)
                               have q19 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q11 2 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q9 11 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9) q18
                               have q20 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q19)
                               have q21 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q11 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q5 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
                               have q24 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 (jog k) q9) (And.right (jog_range k))
                               have q25 := Tropic.Lin.ofGood _ _ _ (jog k) _ _ _ (Tropic.spot_intro q4 q11 4 q10 11 rfl rfl) q24
                               have q36 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                               have q38 := fun (q1 : ¬Scale.Mod G (jog k)) => have q31 := (fun (q28 : Tropic.Good q4 true true (jog k)) => have q29 := (Tropic.Step.sign_zero q4 (jog k) (And.left (jog_range k)) q28 :); (Tropic.Step.cmp_z q4
                                 (Scale.v G) (jog k) q6 q1 q29 :) :); have q33 := (fun (q22 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (jog k) q9) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                 (Tropic.spot_intro q4 q11 3 q9 11 rfl rfl) q22 :); have q26 := (Tropic.Lin.plus q4 q11 true (jog k) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q23 (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 4))) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ _ _ (@Tropic.Lin.radd q4 q11 q10 _ (@Tropic.spot_intro q4 q11 4 q10 11 rfl rfl) q9 _
                                 (Tropic.spot_intro q4 q11 3 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (jog k) 11 rfl rfl) (@Tropic.Op.subRow q4 _ q9))) _ q26 :); (Tropic.Lin.finish q4 q11 true (jog k) true (Tropic.Pack.spot
                                 (Nat.pow 11 1)) (Tropic.spot_intro q4 q11 1 (jog k) 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q27 0
                                 (@Tropic.checked q4 q11 _ 11 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (jog k) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q9 11 rfl rfl)
                                 (Classical.byContradiction q33) (Tropic.Step.cmp_z q4 (Scale.v G) (jog k) q6 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q20) _
                                 (Tropic.Mag.plus _ _ _ _ q21 _ q34) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (jog k) 11 rfl rfl) q1 q8 _ q35 q36 :);
                                 (Tropic.Mag.finish _ _ q37 :)
                               exact Classical.byContradiction q38)
                            | (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _
                               let q2 := -(point G j + jog k)
                               have q3 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               let q6 := Q 507000000
                               let q7 := Tropic.Step.one q5
                               have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                               have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                               let q10 := K⁻¹
                               let q11 := Tropic.Op.sub q5 (jog k) q10
                               let q12 := Tropic.Step.zero q5
                               let q13 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h => q10)) (Tropic.fork q5 5
                                 (Tropic.fork q5 4 (fun h => q11) fun h => point G j) (Tropic.fork q5 6 (fun h => jog k) (Tropic.fork q5 7 (fun h => point G j + jog k) fun h => q12))) }
                               have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 0 q7 15 rfl rfl)
                               have q15 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q14) 2
                               have q20 := fun (q16 : Tropic.Good q5 false false q6) => have q17 := (Iff.mpr (Tropic.Step.inv_good q5 q6 q10 rfl false false) q16 :); have q18 := (Iff.mp (Tropic.Step.inv_good q5 q6 q10 rfl true true)
                                 (Tropic.Step.of_zero q5 q10 true q17) :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q12 q6) (@And.left _ _ (@Q_large _)) q18 :)
                               have q21 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q13 2 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q10 15 rfl rfl) rfl q20
                               have q22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q21)
                               have q23 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q13 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q6 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q9
                               let q25 := Tropic.Step.two q5
                               have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q2 _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 7 _ 15 rfl rfl) q12 _
                                 (@Tropic.spot_intro q5 q13 8 q12 15 rfl rfl) (@Tropic.Op.negRow q5 _))) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q11 _ (Tropic.spot_intro q5 q13 4 q11 15 rfl rfl) q10 _
                                 (Tropic.spot_intro q5 q13 3 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
                               have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q13 7 _ 15 rfl rfl) rfl)) _ q26
                               have q28 := Tropic.Lin.ofGood _ _ false q2 true _ _ (Tropic.spot_intro q5 q13 8 q12 15 rfl rfl) rfl
                               have q29 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q28
                               have q30 := Tropic.spot_intro q5 q13 5 (point G j) 15 rfl rfl
                               have q48 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q5 q13 6 (jog k) 15 rfl rfl) (And.left (jog_range k))
                               have q62 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                               have q64 := fun (q1 : ¬Scale.Mod G q2) => have q36 := (fun (q31 : Tropic.Cmp q5 q25 q2 (point G j)) => have q32 := (Tropic.Step.cmp_link _ _ _ _ q31 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) :);
                                 have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q5 q13 0 q7 15 rfl rfl) (@point_m _ qi1 j) q32 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) _ _ q30 q31 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q5 q13 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) (@Tropic.checked q5 q13 _ 15 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ q35 :) :); have q39 := (fun (q37 : Tropic.Cmp q5 q25 q2 q10) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q7 15 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q1 q9 _ (@Tropic.Mag.plus q5 q13 _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q22) _ (@Tropic.Mag.plus q5 q13 _ _ q23 _ (@Tropic.Mag.weak q5 q13 _ q25 q2 _
                                 (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 3 q10 15 rfl rfl) q37 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v G)))))
                                 (@Tropic.checked q5 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 3 q10 15 rfl rfl) q39 :); have q45 := (fun
                                 (q24 : ¬Tropic.Cmp q5 q25 q2 q11) => have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 4 q11 15 rfl rfl) q24 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                 (Nat.pow 15 3)) q40 (Tropic.Pack.spot (Nat.pow 15 4)) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q30 q36) _ q42 :);
                                 (Tropic.Lin.finish q5 q13 false q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q43) 0 (@Tropic.checked q5 q13 _ 15 rfl rfl)
                                 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) :) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q11 15 rfl rfl)
                                 (Classical.byContradiction q45) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q55 := (fun (q52 : Tropic.Good q5 true false q11) =>
                                 have q53 := (Tropic.Step.sign_zero _ _ q52 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q10) (@And.right _ _ (jog_range k))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) (Tropic.Step.cmp_z q5
                                 (Scale.v G) q2 q7 q1) q53 :) :); have q57 := (fun (q47 : ¬Tropic.Cmp q5 q25 q11 q10) => have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 3 q10 15 rfl rfl) q47 :);
                                 have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _
                                 (@Tropic.Lin.ofZero q5 q13 _ q11 _ (@Tropic.Lin.radd q5 q13 q11 _ (Tropic.spot_intro q5 q13 4 q11 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 3 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 15 rfl rfl)
                                 (@Tropic.Op.subRow q5 _ q10))) _ q50 :); (Tropic.Lin.finish q5 q13 true q11 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q13 4 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) q51 0 (@Tropic.checked q5 q13 _ 15 rfl rfl) q55 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) (Tropic.Step.cmp_z q5
                                 (Scale.v G) q2 q7 q1) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q10 15 rfl rfl) (Classical.byContradiction q57) q58
                                 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q46 _ q59) :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q22) _ q60 :);
                                 have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 15 rfl rfl) q1 q9 _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                               exact Classical.byContradiction q64))

def stepRay (s : Bit) : z.tray.lab.Ray :=
  ⟨fun w => (z.piece w).obj.const _ (offset_m (G:=G) s (level w) (notch w)),
    by unfold level notch; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Obj.legal_const J) (Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (legal_piece z J) ‹Plot x›))) (Plot.app (Plot.app
      (Plot.app (legal_offset J) (legal_auto s J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
      (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J)
      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))))) (Transfer.Prog.plot_read
      ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty skips) J)
      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) (HFin skips)) J) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ HFin skips)) J) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ HFin skips)) J) ‹Plot x›)))))))))) (plot_proof fun i => offset_m s (ifst (isnd (isnd (x i)))) (hval (isnd (isnd (isnd (x i))))))⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_stepRay : Legal z.stepRay := by unfold stepRay level notch; (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 qi2 qi3 qi4
                                                                                    let q6 := internalSpace Dyn
                                                                                    have q7 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                                                                    have q8 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q7
                                                                                    have q9 := @instHFiniteProdObj _ _ qi2 q8
                                                                                    have q10 := @testable_prod _ _ instTestableLevel instTestableJog
                                                                                    have q11 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q10)
                                                                                    have q12 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                                                                    have q13 := @instNonemptyElProdObj _ _ instNonemptyElThrow q12
                                                                                    have q14 := @instNonemptyElProdObj _ _ qi4 q13
                                                                                    let q18 := (Tray.lab (tray z)).Ω
                                                                                    let q26 := ProdObj Level Jog
                                                                                    let q27 := ProdObj Throw q26
                                                                                    have q29 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                                    let q30 := GermKit.U.standard Type
                                                                                    let q31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q30 Transfer.Prog.empty Level) Jog
                                                                                    let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q30 Transfer.Prog.empty Throw) q26
                                                                                    let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q30 Transfer.Prog.empty T) q27
                                                                                    let q38 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2
                                                                                    let q44 := ProdObj Level (HFin skips)
                                                                                    let q45 := ProdObj Throw q44
                                                                                    have q48 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                                    let q49 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty skips
                                                                                    let q53 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q30 Transfer.Prog.empty Level)
                                                                                      (HFin skips)
                                                                                    let q56 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q30 Transfer.Prog.empty Throw) q44
                                                                                    let q59 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q30 Transfer.Prog.empty T) q45
                                                                                    have q73 := fun (q71 : NSA.Obj.El Bit) (q72 : NSA.Obj.El q18) => @offset_m _ qi1 q71 (level q72) (notch q72)
                                                                                    let q81 := (Tray.lab (tray z)).Ω
                                                                                    have q177 := fun (q128 : NSA.Obj.El Bit) => have q170 := (@offset_m _ qi1 q128 :); have q172 := (fun (q129 : Probe) => have q169 := (fun (q130 : Probe)
                                                                                      (q131 : NSA.Obj.El (Arr q130.obj q129.obj)) (q132 : NSA.Obj.El q130.obj → NSA.Obj.El q81) (q133 : Plot q132) => have q134 := (@legal_auto _ _ _
                                                                                      (@Obj.instAllLegal G κ C) V q130 :); have q135 := (@legal_piece _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q130 :); have q136 := (Plot.app (Plot.app
                                                                                      (@Sector.legal_obj G κ C q130) q134) (Plot.app q135 q133) :); have q137 := (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) q128 q130 :); have q140 := (fun
                                                                                      (q138 : NSA.Obj.El q130.obj) => @ifst._proof_1 Level Jog (isnd (isnd (q132 q138))) :); have q142 := (fun (q141 : NSA.Obj.El q130.obj) =>
                                                                                      @isnd._proof_1 Throw q26 (isnd (q132 q141)) :); have q144 := (fun (q143 : NSA.Obj.El q130.obj) => @isnd._proof_1 T q27 (q132 q143) :);
                                                                                      have q145 := (Transfer.Prog.plot_push _ q38 (@legal_auto _ _ _ q29 q37 q130) q133 :); have q146 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i => isnd
                                                                                      (q132 i)) (@legal_auto _ _ _ q29 q34 q130) (@Transfer.Prog.plot_read _ _ _ _ _ _ q144 q145) :); have q147 := (@Transfer.Prog.plot_push _ _ q38 _ _
                                                                                      (fun i => isnd (isnd (q132 i))) (@legal_auto _ _ _ q29 q31 q130) (@Transfer.Prog.plot_read _ _ _ _ _ _ q142 q146) :);
                                                                                      have q148 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_offset _ qi1 q130) q137) (fun i => ifst (isnd (isnd (q132 i))))
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q140 q147) :); have q151 := (fun (q149 : NSA.Obj.El q130.obj) => @hval._proof_1 skips (isnd (isnd (isnd
                                                                                      (q132 q149)))) :); have q154 := (fun (q152 : NSA.Obj.El q130.obj) => @isnd._proof_1 Level (HFin skips) (isnd (isnd (q132 q152))) :); have q156 := (fun
                                                                                      (q155 : NSA.Obj.El q130.obj) => @isnd._proof_1 Throw q44 (isnd (q132 q155)) :); have q158 := (fun (q157 : NSA.Obj.El q130.obj) => @isnd._proof_1 T q45
                                                                                      (q132 q157) :); have q159 := (Transfer.Prog.plot_push _ q38 (@legal_auto _ _ _ q29 q59 q130) q133 :); have q160 := (@Transfer.Prog.plot_push _ _ q38 _ _
                                                                                      (fun i => isnd (q132 i)) (@legal_auto _ _ _ q29 q56 q130) (@Transfer.Prog.plot_read _ _ _ _ _ _ q158 q159) :);
                                                                                      have q161 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i => isnd (isnd (q132 i))) (@legal_auto _ _ _ q29 q53 q130)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q156 q160) :); have q162 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => isnd (isnd (isnd
                                                                                      (q132 i)))) (@legal_auto _ _ _ q48 q49 q130) (@Transfer.Prog.plot_read _ _ _ _ _ _ q154 q161) :); have q163 := (@Plot.app _ _ _ _ _ _ _ _ q148 (fun i =>
                                                                                      hval (isnd (isnd (isnd (q132 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q151 q162) :); have q164 := (Plot.app (Plot.app
                                                                                      (@Obj.legal_const G κ C q130) q136) q163 :); have q167 := (fun (q165 : NSA.Obj.El q130.obj) => @offset_m _ qi1 q128 (ifst (isnd (isnd (q132 q165)))) (hval
                                                                                      (isnd (isnd (isnd (q132 q165))))) :); (@Plot.app _ _ _ _ _ _ _ _ q164 q167 (@plot_proof q130 _ q167) :) :); (@plot_fun q129 (fun i => NSA.Obj.El q81)
                                                                                      (fun i x => Obj.Flag (Sector.obj (piece z x))) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn q81) (fun i x => Flag.instLawSpace) (fun i w =>
                                                                                      Obj.const (Sector.obj (piece z w)) (offset G q128 (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w))))) (q170 (ifst (isnd (isnd w))) (hval (isnd (isnd
                                                                                      (isnd w)))))) q169 :) :); have q175 := (fun (q173 : NSA.Obj.El q81) => @offset_m _ qi1 q128 (ifst (isnd (isnd q173))) (notch q173) :); have q176 := (@id
                                                                                      (Legal fun w => Obj.const (Sector.obj (piece z w)) (offset G q128 (ifst (isnd (isnd w))) (notch w)) (q175 w)) q172 :); (id q176 :)
                                                                                    exact fun (q1 : Probe) => have q127 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Bit) (q5 : Plot q4) =>
                                                                                      have q70 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q2.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El q18) (q19 : Plot q17) =>
                                                                                      have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q21 := (Plot.app (@legal_piece _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q15) q19 :);
                                                                                      have q22 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q15) q20) q21 :); have q23 := (Plot.app (@legal_ieval_const q15.obj q2.obj q16 q15)
                                                                                      (plot_id q15) :); have q24 := (Plot.app (@legal_offset _ qi1 q15) (Plot.app (Plot.asLegal q5 q15) q23) :); have q28 := (fun (q25 : NSA.Obj.El q15.obj) =>
                                                                                      @ifst._proof_1 Level Jog (isnd (isnd (q17 q25))) :); have q33 := (fun (q32 : NSA.Obj.El q15.obj) => @isnd._proof_1 Throw q26 (isnd (q17 q32)) :);
                                                                                      have q36 := (fun (q35 : NSA.Obj.El q15.obj) => @isnd._proof_1 T q27 (q17 q35) :); have q39 := (Transfer.Prog.plot_push _ q38
                                                                                      (@legal_auto _ _ _ q29 q37 q15) q19 :); have q40 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i => isnd (q17 i)) (@legal_auto _ _ _ q29 q34 q15)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q39) :); have q41 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i => isnd (isnd (q17 i)))
                                                                                      (@legal_auto _ _ _ q29 q31 q15) (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q40) :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ q24 (fun i => ifst (isnd (isnd
                                                                                      (q17 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q41) :); have q47 := (fun (q43 : NSA.Obj.El q15.obj) => @hval._proof_1 skips (isnd (isnd (isnd
                                                                                      (q17 q43)))) :); have q52 := (fun (q50 : NSA.Obj.El q15.obj) => @isnd._proof_1 Level (HFin skips) (isnd (isnd (q17 q50))) :); have q55 := (fun
                                                                                      (q54 : NSA.Obj.El q15.obj) => @isnd._proof_1 Throw q44 (isnd (q17 q54)) :); have q58 := (fun (q57 : NSA.Obj.El q15.obj) => @isnd._proof_1 T q45
                                                                                      (q17 q57) :); have q60 := (Transfer.Prog.plot_push _ q38 (@legal_auto _ _ _ q29 q59 q15) q19 :); have q61 := (@Transfer.Prog.plot_push _ _ q38 _ _
                                                                                      (fun i => isnd (q17 i)) (@legal_auto _ _ _ q29 q56 q15) (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q60) :);
                                                                                      have q62 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i => isnd (isnd (q17 i))) (@legal_auto _ _ _ q29 q53 q15)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 q61) :); have q63 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => isnd (isnd (isnd (q17 i))))
                                                                                      (@legal_auto _ _ _ q48 q49 q15) (@Transfer.Prog.plot_read _ _ _ _ _ _ q52 q62) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q42 (fun i => hval (isnd (isnd
                                                                                      (isnd (q17 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q63) :); have q65 := (Plot.app (Plot.app (@Obj.legal_const G κ C q15) q22) q64 :);
                                                                                      have q68 := (fun (q66 : NSA.Obj.El q15.obj) => @offset_m _ qi1 (q4 (ieval q16 q66)) (level (q17 q66)) (notch (q17 q66)) :);
                                                                                      (@Plot.app _ _ _ _ _ _ _ _ q65 q68 (@plot_proof q15 _ q68) :) :); have q74 := (@plot_fun q2 (fun i => NSA.Obj.El q18) (fun i x => Obj.Flag (Sector.obj
                                                                                      (piece z x))) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn q18) (fun i x => Flag.instLawSpace) (fun i w => Obj.const (Sector.obj (piece z w))
                                                                                      (offset G (q4 i) (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w))))) (q73 (q4 i) w)) q70 :); have q75 := (Plot.app (@Ray.legal_mk G κ C (Tray.lab
                                                                                      (tray z)) q2) q74 :); have q125 := (fun (q76 : NSA.Obj.El q2.obj) => have q118 := (@offset_m _ qi1 (q4 q76) :); have q120 := (fun (q77 : Probe) =>
                                                                                      have q117 := (fun (q78 : Probe) (q79 : NSA.Obj.El (Arr q78.obj q77.obj)) (q80 : NSA.Obj.El q78.obj → NSA.Obj.El q81) (q82 : Plot q80) =>
                                                                                      have q83 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q78 :); have q84 := (Plot.app (@legal_piece _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q78) q82 :);
                                                                                      have q85 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q78) q83) q84 :); have q86 := (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) (q4 q76) q78 :);
                                                                                      have q88 := (fun (q87 : NSA.Obj.El q78.obj) => @ifst._proof_1 Level Jog (isnd (isnd (q80 q87))) :); have q90 := (fun (q89 : NSA.Obj.El q78.obj) =>
                                                                                      @isnd._proof_1 Throw q26 (isnd (q80 q89)) :); have q92 := (fun (q91 : NSA.Obj.El q78.obj) => @isnd._proof_1 T q27 (q80 q91) :);
                                                                                      have q93 := (Transfer.Prog.plot_push _ q38 (@legal_auto _ _ _ q29 q37 q78) q82 :); have q94 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i => isnd
                                                                                      (q80 i)) (@legal_auto _ _ _ q29 q34 q78) (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q93) :); have q95 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i =>
                                                                                      isnd (isnd (q80 i))) (@legal_auto _ _ _ q29 q31 q78) (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q94) :); have q96 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                      (@legal_offset _ qi1 q78) q86) (fun i => ifst (isnd (isnd (q80 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q95) :); have q99 := (fun
                                                                                      (q97 : NSA.Obj.El q78.obj) => @hval._proof_1 skips (isnd (isnd (isnd (q80 q97)))) :); have q102 := (fun (q100 : NSA.Obj.El q78.obj) =>
                                                                                      @isnd._proof_1 Level (HFin skips) (isnd (isnd (q80 q100))) :); have q104 := (fun (q103 : NSA.Obj.El q78.obj) => @isnd._proof_1 Throw q44 (isnd
                                                                                      (q80 q103)) :); have q106 := (fun (q105 : NSA.Obj.El q78.obj) => @isnd._proof_1 T q45 (q80 q105) :); have q107 := (Transfer.Prog.plot_push _ q38
                                                                                      (@legal_auto _ _ _ q29 q59 q78) q82 :); have q108 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i => isnd (q80 i)) (@legal_auto _ _ _ q29 q56 q78)
                                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q106 q107) :); have q109 := (@Transfer.Prog.plot_push _ _ q38 _ _ (fun i => isnd (isnd (q80 i)))
                                                                                      (@legal_auto _ _ _ q29 q53 q78) (@Transfer.Prog.plot_read _ _ _ _ _ _ q104 q108) :); have q110 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _
                                                                                      (fun i => isnd (isnd (isnd (q80 i)))) (@legal_auto _ _ _ q48 q49 q78) (@Transfer.Prog.plot_read _ _ _ _ _ _ q102 q109) :);
                                                                                      have q111 := (@Plot.app _ _ _ _ _ _ _ _ q96 (fun i => hval (isnd (isnd (isnd (q80 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q99 q110) :);
                                                                                      have q112 := (Plot.app (Plot.app (@Obj.legal_const G κ C q78) q85) q111 :); have q115 := (fun (q113 : NSA.Obj.El q78.obj) => @offset_m _ qi1 (q4 q76)
                                                                                      (ifst (isnd (isnd (q80 q113)))) (hval (isnd (isnd (isnd (q80 q113))))) :); (@Plot.app _ _ _ _ _ _ _ _ q112 q115 (@plot_proof q78 _ q115) :) :);
                                                                                      (@plot_fun q77 (fun i => NSA.Obj.El q81) (fun i x => Obj.Flag (Sector.obj (piece z x))) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn q81)
                                                                                      (fun i x => Flag.instLawSpace) (fun i w => Obj.const (Sector.obj (piece z w)) (offset G (q4 q76) (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w)))))
                                                                                      (q118 (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w)))))) q117 :) :); have q123 := (fun (q121 : NSA.Obj.El q81) => @offset_m _ qi1 (q4 q76) (ifst (isnd
                                                                                      (isnd q121))) (notch q121) :); have q124 := (@id (Legal fun w => Obj.const (Sector.obj (piece z w)) (offset G (q4 q76) (ifst (isnd (isnd w))) (notch w))
                                                                                      (q123 w)) q120 :); (id q124 :) :); (@Plot.app _ _ _ _ _ _ _ _ q75 q125 (@plot_proof q2 _ q125) :) :);
                                                                                      (@plot_fun q1 (fun i => NSA.Obj.El Bit) (fun i x => Ray (Tray.lab (tray z))) q6 (Space.hom q6 (Flag.space C)) (fun i => instLawElInternalSpaceDyn Bit)
                                                                                         (fun i x => Ray.instLawHomInternalSpaceDynSpace) (fun i s =>
                                                                                         { val := fun w => Obj.const (Sector.obj (piece z w)) (offset G s (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w)))))
                                                                                             (q73 s w), legal := q177 s }) q127 :))

theorem step_val (s w) :
    z.stepRay s w = (z.piece w).obj.const _ (offset_m (G:=G) s (level w) (notch w)) := rfl

set_option maxHeartbeats 4000000 in
theorem step_mild (s) : (z.stepRay s).Mild (pearl G) := by
  have a : (z.cast full).Mild (pearl G) := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2 qi3 qi4
                                               have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                               have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
                                               have q4 := @instHFiniteProdObj _ _ qi2 q3
                                               have q5 := @testable_prod _ _ instTestableLevel instTestableJog
                                               have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
                                               have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                               have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
                                               have q9 := @instNonemptyElProdObj _ _ qi4 q8
                                               let q10 := Q 506000000
                                               have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                                               let q14 := Tropic.Step.one q13
                                               have q15 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 510000000 rfl
                                               let q16 := Q 509100000
                                               have q17 := @Iff.mp _ (¬Tropic.Cmp q13 q16 (Q 510000000) q14) (@Iff.refl _) (Q_gap q15)
                                               have q18 := Tropic.Step.cmp_link q13 (Scale.v G) (Q 510000000) q14 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17)
                                               let q19 := Scale.R.val (Scale.res G q10)
                                               let q20 := q10 - q19
                                               let q21 := Tropic.Step.cost q13 q19
                                               let q22 := Scale.R.val (Scale.res G q16)
                                               let q23 := q16 - q22
                                               let q24 : (Tropic.Basis q13) := { base := 9, env := Tropic.fork q13 5 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q20) (Tropic.fork q13 1 (fun h => q14) fun h => q21)) (Tropic.fork q13 3
                                                                                   (fun h => q19) (Tropic.fork q13 4 (fun h => q16) fun h => Tropic.Step.cost q13 q22))) (Tropic.fork q13 8 (Tropic.fork q13 6 (fun h => q22) (Tropic.fork q13 7
                                                 (fun h => Scale.R.val (Ray.energy (cast z full))) fun h => q10)) (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q10) fun h => q23) (Tropic.fork q13 11 (fun h =>
                                                 Q 510000000) fun h => Tropic.Step.cost q13 q16))) }
                                               have q25 := Tropic.spot_intro q13 q24 5 (Tropic.Step.cost q13 q22) 9 rfl rfl
                                               have q26 := Tropic.Mag.rootMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q10 q22) (Scale.v G))
                                               have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
                                               have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ (@Tropic.spot_intro q13 _ 1 q14 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q25 q27)
                                               have q33 := Tropic.spot_intro q13 q24 11 (Q 510000000) 9 rfl rfl
                                               have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _ q33 q17 q18 _ (@Tropic.Mag.weak q13 q24 _ _ _ _ q33 q14 _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl)
                                                 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rightMark q13 _ q16 _ (@Tropic.Mag.rootMark q13 _))) (@Tropic.checked q13 q24 _ 9 rfl rfl)
                                               have q35 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509100000 rfl
                                               have q36 := @Iff.mp _ (¬Tropic.Cmp q13 q10 q16 q14) (@Iff.refl _) (Q_gap q35)
                                               let q37 := Tropic.Step.two q13
                                               have q38 := Tropic.spot_intro q13 q24 12 (Tropic.Step.cost q13 q16) 9 rfl rfl
                                               have q39 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 q16 (Scale.v G))
                                               have q40 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q13 q16) (Tropic.Step.cmp_z _ _ _ _ q36) q39
                                               have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q24 _ q16 _ (@Tropic.spot_intro q13 q24 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q13 _ q16 _ (@Tropic.Mag.rootMark q13 _))) _ q40
                                               have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q24 _ _ (@Tropic.Mag.ofOne q13 q24 _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl))) _ q41
                                               have q45 := fun (q32 : ¬Tropic.Cmp q13 (Scale.v G) q16 q14) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _
                                                 (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) q32 q18 _ q42 (@Tropic.checked q13 q24 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q43) :)
                                               have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (Classical.byContradiction q45)
                                               have q47 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q23) (@Iff.refl _) q46
                                               have q49 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _ (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@Q_large _))) q18
                                               have q52 := fun (q31 : Tropic.Promo q13 true q16 q23) => have q48 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q36) :);
                                                 have q50 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) _ _ (Tropic.spot_intro q13 q24 10 q23 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q31)
                                                 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q13 (Scale.v G)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 10 q23 9 rfl rfl) _ _
                                                 (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) q47 q48 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q13 q24 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :)
                                               have q53 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q24 10 q23 9 rfl rfl) q52
                                               have q57 := fun (q29 : ¬Tropic.Promo q13 true q16 q22) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q24 6 q22 9 rfl rfl) q29 :); have q54 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q24 _ q16 _
                                                 (@Tropic.Lin.radd q13 q24 q23 _ (@Tropic.spot_intro q13 q24 10 q23 9 rfl rfl) q22 _ (Tropic.spot_intro q13 q24 6 q22 9 rfl rfl) q16 _ (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl)
                                                 (@Tropic.Op.subRow q13 q16 q22))) _ q54 :); (Tropic.Lin.finish q13 q24 true q16 true (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 9 10))))) q55 0 (@Tropic.checked q13 q24 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q13 _ q16) (@And.left _ _ (@Q_large _))) :)
                                               have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                               have q59 := Tropic.Step.cmp_link _ q37 _ _ q58 (Tropic.Step.cmp_z _ _ _ _ q36)
                                               have q60 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q10 q22) (Scale.v G))
                                               have q61 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q13 q24 6 q22 9 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q13 q22) q59 q60
                                               have q62 := Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.weak q13 q24 _ q37 q16 _ (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) q22 _ (Tropic.spot_intro q13 q24 6 q22 9 rfl rfl) q58
                                                 (Tropic.Step.cmp_z _ _ _ _ q36) q60)
                                               have q63 := Tropic.checked q13 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                               have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _ (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) q36 q18 _ (Tropic.Mag.plus _ _ _ _ q28 _ q62) q63
                                               have q65 := Tropic.spot_intro q13 q24 7 (Scale.R.val (Ray.energy (cast z full))) 9 rfl rfl
                                               have q71 := fun (q69 : Tropic.Good q13 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q13 true true q10) (Tropic.Op.ltNot q13 (Tropic.Step.zero q13) q10) (@And.left _ _ (@Q_large _))
                                                 (Tropic.Step.of_zero q13 q10 true q69)
                                               have q72 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q13 q24 8 q10 9 rfl rfl) _ _ (@Tropic.spot_intro q13 q24 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q13 q10) q71 q60
                                               have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q24 _ q10 _ (@Tropic.spot_intro q13 q24 9 _ 9 rfl rfl) (@Tropic.Mag.leftMark q13 _ q10 q22 (Tropic.Mag.leftMark _ _ _ _ q26))) _ q72
                                               have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q24 _ _ (@Tropic.Mag.ofOne q13 q24 _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl))) _ q73
                                               have q81 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q13 q24 _ (@Tropic.Lin.radd q13 q24 q20 _ (@Tropic.spot_intro q13 q24 0 q20 9 rfl rfl) q19 _
                                                 (Tropic.spot_intro q13 q24 3 q19 9 rfl rfl) q10 _ (Tropic.spot_intro q13 q24 8 q10 9 rfl rfl) (@Tropic.Op.subRow q13 q10 q19)))
                                               have q84 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl)
                                               have q85 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q84)
                                               have q88 := fun (q86 : Tropic.Good q13 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q86)
                                               have q91 := @RTrop.grow G (nGoal G) (Ray.energy (cast z full)) 1
                                               have q92 := @Iff.mp _ (Tropic.Cmp q13 q19 (Scale.R.val (Ray.energy (cast z full))) q14) q91 (@cast_mild _ qi1 _ _ _ _ qi2 qi3 qi4 pos z full)
                                               have q96 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 q22 q10)
                                               have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q24 _ _ q84) _ (@Tropic.Mag.marked q13 q24 _ q22 _ q25 (@Tropic.Mag.leftMark q13 _ q22 q10 (@Tropic.Mag.rootMark q13 _)))
                                               have q104 := Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.plus q13 q24 _ _ (@Tropic.Mag.weak q13 q24 _ q37 q22 _ (Tropic.spot_intro q13 q24 6 q22 9 rfl rfl) _ _ q25
                                                 (Tropic.Step.cost_lb q13 q22) q59 q96) _ (@Tropic.Mag.weak q13 q24 _ q37 q16 _ (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) q22 _ (Tropic.spot_intro q13 q24 6 q22 9 rfl rfl) q58
                                                 (Tropic.Step.cmp_z _ _ _ _ q36) q96))
                                               have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _ (Tropic.spot_intro q13 q24 4 q16 9 rfl rfl) q36 q18 _ q104 q63
                                               have q116 := fun (q1 : ¬Ray.Mild (pearl G) (cast z full)) => have q67 := (fun (q66 : Tropic.Cmp q13 q22 (Scale.R.val (Ray.energy (cast z full))) q14) => q1 (@Iff.mpr _ _
                                                 (@RTrop.grow G _ _ _) q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _ q65 q67 q18 _ (@Tropic.Mag.weak q13 q24 _ _ _ _ q65 q14 _
                                                 (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_z q13 q22 _ q14 q67) (@Tropic.Mag.rightMark q13 _ _ _ q26)) (@Tropic.checked q13 q24 _ 9 rfl rfl) :);
                                                 have q77 := (fun (q11 : ¬Tropic.Cmp q13 (Scale.v G) q10 q14) => have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _
                                                 (Tropic.spot_intro q13 q24 8 q10 9 rfl rfl) q11 q18 _ q74 (@Tropic.checked q13 q24 _ 9 rfl rfl) :); have q76 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q68) q75 :);
                                                 (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q77) :); have q79 := (@Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q20)
                                                 (@Iff.refl _) q78 :); have q95 := (fun (q83 : Tropic.Cmp q13 q37 q21 q14) => have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q24 2 q21 9 rfl rfl) _ _
                                                 (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) q83 q88 (Tropic.Mag.twoMark q13 q22) :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q24 2 q21 9 rfl rfl) _
                                                 (Tropic.Mag.plus _ _ _ _ q85 _ q89) (@Tropic.checked q13 q24 _ 9 rfl rfl) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) q92
                                                 (Tropic.Step.cmp_z _ _ _ _ q67) q90 :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _ q65 q67 q18 _ q93
                                                 (@Tropic.checked q13 q24 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :); have q97 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q13 q24 2 q21 9 rfl rfl) _ _
                                                 (Tropic.spot_intro q13 q24 3 q19 9 rfl rfl) (Tropic.Step.cost_ub _ _ q95) q88 q96 :); have q98 := (Tropic.Mag.plus _ _ _ _ q97 _ (@Tropic.Mag.marked q13 q24 _ q10 _
                                                 (@Tropic.spot_intro q13 q24 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q13 _ q22 q10 (@Tropic.Mag.rootMark q13 _))) :); have q107 := (fun (q82 : Tropic.Cmp q13 q37 q19 q10) =>
                                                 have q99 := (Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.plus q13 q24 _ _ (@Tropic.Mag.weak q13 q24 _ q37 q10 _ (Tropic.spot_intro q13 q24 8 q10 9 rfl rfl) _ _
                                                 (@Tropic.spot_intro q13 q24 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q13 q10) q71 q96) _ (@Tropic.Mag.weak q13 q24 _ q37 q19 _ (Tropic.spot_intro q13 q24 3 q19 9 rfl rfl) q10 _
                                                 (Tropic.spot_intro q13 q24 8 q10 9 rfl rfl) q82 (@Tropic.Step.cmp_link q13 q37 q21 q19 (Tropic.Step.cost_ub _ _ q95) q88) q96)) :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (Tropic.spot_intro q13 q24 2 q21 9 rfl rfl) _ q99 (@Tropic.checked q13 q24 _ 9 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) q92
                                                 (Tropic.Step.cmp_z _ _ _ _ q67) q100 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q14 9 rfl rfl) _ _ q65 q67 q18 _ q101
                                                 (@Tropic.checked q13 q24 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q105) :) :); have q108 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                 (Tropic.spot_intro q13 q24 8 q10 9 rfl rfl) q107 :); have q111 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.cost_ub _ _ q95) q88 :); have q113 := (fun
                                                 (q80 : ¬Tropic.Cmp q13 q37 q19 q20) => have q109 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q24 0 q20 9 rfl rfl) q80 :); have q110 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q108 (Tropic.Pack.spot (Nat.pow 9 0)) q109 :); (Tropic.Lin.finish q13 q24 false q19 true (Tropic.Pack.spot (Nat.pow 9 3))
                                                 (Tropic.spot_intro q13 q24 3 q19 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Pack.spot (Nat.pow 9 0))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q81 _ q110) 0 (@Tropic.checked q13 q24 _ 9 rfl rfl) q111 :) :); have q114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q111 :);
                                                 have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q79 q114 _ (@Tropic.Mag.plus q13 q24 _ _
                                                 (@Tropic.Mag.plus q13 q24 _ _ (@Tropic.Mag.ofUnit q13 q24 _ _ (Tropic.Mag.negUnit _ _ _ q84)) _ (@Tropic.Mag.scaleLB q13 q24 _ q19 _ (Tropic.spot_intro q13 q24 2 q21 9 rfl rfl))) _
                                                 (@Tropic.Mag.plus q13 q24 _ _ (@Tropic.Mag.weak q13 q24 _ q37 q21 _ (Tropic.spot_intro q13 q24 2 q21 9 rfl rfl) q19 _ (Tropic.spot_intro q13 q24 3 q19 9 rfl rfl)
                                                 (Tropic.Step.cost_ub _ _ q95) q88 (Tropic.Mag.twoMark q13 (Scale.v G))) _ (@Tropic.Mag.weak q13 q24 _ q37 q19 _ (Tropic.spot_intro q13 q24 3 q19 9 rfl rfl) q20 _
                                                 (Tropic.spot_intro q13 q24 0 q20 9 rfl rfl) (Classical.byContradiction q113) q111 (Tropic.Mag.twoMark q13 (Scale.v G))))) (@Tropic.checked q13 q24 _ 9 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q115 :)
                                               exact Classical.byContradiction q116)
  have h : (z.stepRay s).energy ≤ 2 * (z.pole.energy + 1) := by
    (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Flag.pair (Obj.const (Sector.obj (piece z w)) (offset G s (level w) (notch w)) (offset_m s (level w) (notch w))) (Obj.const (Sector.obj (piece z w)) (offset G s (level w) (notch w))
       (offset_m s (level w) (notch w))) ≤ 2 * (Flag.pair (Obj.const (Sector.obj (piece z w)) (point G (level w)) (point_m (level w))) (Obj.const (Sector.obj (piece z w)) (point G (level w)) (point_m (level w))) + dim (Sector.obj
       (piece z w))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
        have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
        have q3 := @instHFiniteProdObj _ _ qi2 q2
        have q4 := @testable_prod _ _ instTestableLevel instTestableJog
        have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
        have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
        have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
        have q8 := @instNonemptyElProdObj _ _ qi4 q7
        have q9 := @Ray.stat_energy G κ C (Tray.lab (tray z)) (stepRay z s)
        have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q11 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), Flag.pair ((stepRay z s).val w) ((stepRay z s).val w) ≤ 2 * (Flag.pair ((pole z).val w) ((pole z).val w) + dim ((Tray.lab (tray z)).V w))) q0
        exact Stat.le q9 (@Stat.mul G κ C _ _ _ (@Stat.add G κ C _ _ _ _ _ (@Ray.stat_energy G κ C _ _) (@stat_one G κ C _)) _) q11)); intro w
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → offset G s (level w) (notch w) * offset G s (level w) (notch w) ≤ 2 * (point G (level w) * point G (level w) + 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
        have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
        have q3 := @instHFiniteProdObj _ _ qi2 q2
        have q4 := @testable_prod _ _ instTestableLevel instTestableJog
        have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
        have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
        have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
        have q8 := @instNonemptyElProdObj _ _ qi4 q7
        have q9 := @Stage.Eval.const _ κ C ((Tray.lab (tray z)).V w) ((cast z full).val w) ((cast z full).val w) (stageOf ((cast z full).val w) ((cast z full).val w)) _ (@point_m _ qi1 (level w))
        have q10 := @Stage.dim G κ C ((Tray.lab (tray z)).V w) ((cast z full).val w) ((cast z full).val w) (stageOf ((cast z full).val w) ((cast z full).val w))
        have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q12 := Stage.Val.mul_l (Stage.Val.add (Stage.Eval.pair q9 q9) q10) (@Stage.scalar_default G 2)
        have q13 := @Stage.Eval.const _ κ C ((Tray.lab (tray z)).V w) ((cast z full).val w) ((cast z full).val w) (stageOf ((cast z full).val w) ((cast z full).val w)) _ (@offset_m _ qi1 s (level w) (notch w))
        have q14 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (offset G s (level w) (notch w) * offset G s (level w) (notch w)) (@HMul.hMul
          (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (point G (level w) * point G (level w) + 1))) q0
        exact Stage.finish _ (Stage.le (Stage.Eval.pair q13 q13) q12) q14))
    intros; unfold offset; split
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _ _ _ _ _ _ _ _
       let q2 := fixed ℝ
       let q3 := jog (notch w)
       let q4 := q3 * q3
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q6 := point G (level w)
       let q7 := q6 * q6
       let q8 := q7 + 1
       let q9 := 2 * q8
       have q10 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
       have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q12 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
       let q13 := Q 507000000
       let q14 := Tropic.Step.one q12
       have q15 := @Iff.mp _ (¬Tropic.Cmp q12 q13 (Q 510000000) q14) (@Iff.refl _) (Q_gap q10)
       have q16 := Tropic.Step.cmp_link q12 (Scale.v G) (Q 510000000) q14 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q15)
       let q18 := Tropic.Step.two q12
       have q19 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))
       have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
       let q21 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))
       have q22 := Tropic.X.NF.scale q12 q14 2 q21 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))) 0 2 1 0 rfl (Tropic.Op.castRow q12 2)
         (Tropic.X.NF.one q12) q20
       have q25 := fun (q23 : ¬Tropic.Good q12 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q12 2) (Tropic.Step.sign_cover _ _ q23)
       have q26 := Tropic.X.D.good _ _ q14 _ _ _ q22 (Classical.byContradiction q25)
       have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
       have q28 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q26 q27) (Tropic.X.NF.one q12)
       have q29 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q3 _ _ _ 1 1 q19
       have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
       let q31 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q3 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12)))
       let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q3 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))
       let q33 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q32
       have q34 := Tropic.X.NF.mul q12 q3 q3 q4 q31 q31 q33 rfl (Tropic.X.NF.atom q12 q3) (Tropic.X.NF.atom q12 q3) q30
       have q36 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q32
       have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q36 rfl
       have q38 := @Cash.Proof.preB _ (Tropic.X.NF.setup q12) q6 _ _ _ 1 1 q19
       have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
       let q40 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q6 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12)))
       let q41 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q6 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))
       let q42 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q41
       have q43 := Tropic.X.NF.mul q12 q6 q6 q7 q40 q40 q42 rfl (Tropic.X.NF.atom q12 q6) (Tropic.X.NF.atom q12 q6) q39
       have q44 := Tropic.X.D.good q12 true q14 false q7 q42 q43 (Tropic.Step.square q12 q6 q7 rfl)
       have q45 := Tropic.Op.scaleMul q12 2 q8 q9 1 2 rfl (Tropic.Op.castRow q12 2)
       have q46 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q42 q21
       have q47 := Tropic.X.NF.add _ q7 q14 q8 _ _ _ rfl q43 (Tropic.X.NF.one q12) q46
       have q48 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q41
       have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q48 rfl
       let q50 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨2, 0, 0⟩) q41
       have q51 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))) q50
       have q52 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q20 q49 q51
       have q53 := Tropic.X.NF.scale q12 q8 q9 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q21 q42) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12)
         (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))) q50) 0 2 1 0 (@Eq.refl Bool true) q45 q47 q52
       have q54 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q33
       have q55 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q56 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q41 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q57 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q12))
       have q58 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q55 q56 q57
       have q59 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q58 q54
       have q60 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q4 q9) q34 q53 q59
       have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q36 rfl
       have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q19 rfl
       have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q48 rfl
       let q68 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))
       let q69 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q41
       have q70 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q69
       have q71 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q66 q67 q70
       let q72 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q69
       let q73 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 1⟩) q32
       have q74 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q72 q73
       have q75 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q71 q65 q74
       have q76 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q77 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68
       have q78 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q76 q77
       have q79 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q73
       have q80 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q72 q73 q42 q68 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q73) q78 q79
       have q82 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q32 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
       have q83 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q82 q77
       have q85 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q90 := Tropic.Op.mul q12 q3 q13
       let q91 : (Tropic.Basis q12) := { base := 21, env := Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q3) (Tropic.fork q12 3 (fun h => q4) fun h => q90)) }
       have q93 := @Iff.mp _ (¬Tropic.Cmp q12 q18 q13 q14) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q94 := Tropic.Mag.strong _ _ q18 _ _ _ (Tropic.spot_intro q12 q91 0 q14 21 rfl rfl) _ _ (Tropic.spot_intro q12 q91 1 q13 21 rfl rfl) q93 q16
       let q101 := K⁻¹
       have q102 := Tropic.Step.inv_good q12 q13 q101 rfl false false
       have q106 := fun (q100 : Tropic.Good q12 false false q13) => have q103 := (Tropic.Step.of_zero q12 q101 true (Iff.mpr q102 q100) :); have q104 := (Iff.mp (Tropic.Step.inv_good q12 q13 q101 rfl true true) q103 :);
         (@Iff.mp (0 < q13) (¬Tropic.Good q12 true true q13) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q13) (@And.left _ _ (@Q_large _)) q104 :)
       have q113 := fun (q111 : ¬Tropic.Good q12 true false q101) => @Iff.mp (0 < q13) (¬Tropic.Good q12 true true q13) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q13) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
         (Tropic.Step.inv_good q12 q13 q101 rfl true true) (@Tropic.Step.sign_cover q12 q101 q111))
       have q114 := Iff.mp (Tropic.Step.inv_good q12 q13 q101 rfl true false) (Classical.byContradiction q113)
       have q115 := Tropic.Step.prod_sign q12 q3 q13 q90 (@Eq.refl (NSA.Obj.El q2) q90) false false (And.left (jog_range (notch w))) q114
       have q117 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q118 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q101 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))
       have q119 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q118
       have q120 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q13 _ _ _ 1 q119
       have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 rfl
       let q122 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q13 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q12))
       have q123 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q122
       have q124 := @Cash.Proof.preR _ (Tropic.X.NF.setup q12) q3 _ _ _ 1 q123
       have q125 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
       let q126 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q13 1 q118
       let q127 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q126
       let q128 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q3 1 q122
       let q129 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q128
       have q130 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q127 q129
       have q131 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q121 q125 q130
       let q132 := Tropic.Op.sub q12 q3 q101
       let q133 := Tropic.Op.mul q12 q13 q132
       have q134 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q135 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q31
       let q136 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q118
       have q137 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q118) q31 q136 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) q31 q134 q135
       have q138 := Tropic.X.NF.sub q12 q3 q101 q132 q31 q136 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q118) q31) (Tropic.Op.subRow q12 q3 q101)
         (Tropic.X.NF.atom q12 q3) (Tropic.X.NF.atom q12 q101) q137
       have q139 := Tropic.X.NF.mul _ q13 _ q133 _ _ _ (@Eq.refl (NSA.Obj.El q2) q133) (Tropic.X.NF.atom q12 q13) q138 q131
       have q140 := @Iff.mp _ (Tropic.Good q12 true true q132) (Tropic.Op.leSub q12 q3 q101) (And.right (jog_range (notch w)))
       have q141 := Tropic.Step.prod_sign _ _ _ q133 (@Eq.refl (NSA.Obj.El q2) q133) _ _ q114 q140
       have q142 := Tropic.X.D.good q12 true q90 true q133 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q127 q129) q139 q141
       have q143 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q144 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q145 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q126
       let q146 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q128
       have q147 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q127 q129 q145 q146 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q12)) q143 q144 q57
       let q148 := Tropic.Op.mul q12 q13 q101
       let q149 := Tropic.Op.mul q12 (Tropic.Op.sub q12 q148 q14) q21
       have q150 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q145
       have q151 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q145 q21 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) q145 q85 q150
       have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
       let q153 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q122
       have q154 := Tropic.X.NF.mul q12 q13 q101 q148 q153 q136 q145 (@Eq.refl (NSA.Obj.El q2) q148) (Tropic.X.NF.atom q12 q13) (Tropic.X.NF.atom q12 q101) q152
       have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q148 q14) q154 (Tropic.X.NF.one q12) q151
       have q156 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q19 rfl
       have q157 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q126
       have q158 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 (@Eq.refl Bool true)
       have q159 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q145
       let q160 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q145
       have q161 := @Cash.Proof.mulL (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q145 q21 q68 q145 q160 q156 q158 q159
       have q162 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q149) q155 (@Eq.refl (NSA.Obj.El q2) q21) q161
       have q163 := Tropic.Step.of_zero _ q149 true (Tropic.X.clearEq q12 q13 q101 q21 rfl q106)
       have q164 := Tropic.X.D.good q12 true q90 true q149 q160 q162 q163
       have q165 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q166 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q68 q145 q21 q127 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (NSA.Obj.El q2)
         (Tropic.X.NF.setup q12)) q85 q165 q57
       have q167 := Tropic.X.D.negate q12 true q90 q160 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q21 q127) q164 q166
       have q168 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q21
       have q169 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q165 q168
       have q170 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q21 q146
       have q171 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q145 q146 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q21 q127) q21 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q21 q146) q169 q170
       have q172 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q142 q147) q167 q171
       have q173 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q146
       have q174 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q21 q146 q68 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q12)) q146 q85 q173
       have q176 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q122
       have q177 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q3 _ _ _ 1 q176
       have q178 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
       have q179 := Tropic.X.NF.mul q12 q3 q13 q90 q31 q153 q129 (@Eq.refl (NSA.Obj.El q2) q90) (Tropic.X.NF.atom q12 q3) (Tropic.X.NF.atom q12 q13) q178
       have q180 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q187 := Tropic.checked q12 q91 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 1)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.times (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) 2))))) 21 rfl rfl
       have q189 := fun (q1 : ¬q4 ≤ q9) => have q63 := (fun (q61 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 q4 q9)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q4 q9) (@Tropic.Step.sign_cover q12 _ q61)) :);
         have q64 := (Tropic.X.D.good _ _ q14 _ _ _ q60 (Classical.byContradiction q63) :); have q81 := (Tropic.X.D.plus _ _ _ _ _ _ q44 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q64 q75) q80 :); have q88 := (fun
         (q17 : ¬Tropic.Cmp q12 q18 q14 q4) => have q35 := (Tropic.X.D.small q12 true q14 true q4 q33 q34 q17 :); have q84 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q35 q37) q81 q83 :);
         have q86 := (Tropic.X.D.doneNeg _ _ _ _ _ q84 (Tropic.X.NF.one q12) q85 :); (Tropic.Step.cmp_link q12 (Scale.v G) (Q 510000000) q14 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Step.sign_zero _ _ q28 q86) :) :);
         have q89 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) q16 :); have q92 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q91 2 q3 21 rfl rfl) _ _ (Tropic.spot_intro q12 q91 2 q3 21 rfl rfl) _ _
         (Tropic.spot_intro q12 q91 3 q4 21 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q4) q89 :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q92) _ q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _
         (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 0 q14 21 rfl rfl))) _ q95 :); have q99 := (fun (q97 : Tropic.Good q12 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) q16
         (Tropic.Step.prod_left q12 q3 q3 q4 rfl q97) :); have q107 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q91 2 q3 21 rfl rfl) _ _ (Tropic.spot_intro q12 q91 1 q13 21 rfl rfl) _ _
         (Tropic.spot_intro q12 q91 4 q90 21 rfl rfl) rfl (Tropic.Step.prod_nz q12 q3 q13 q90 rfl q99 q106) :); have q108 := (Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q107) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q12 q91 0 q14 21 rfl rfl) _ _ (Tropic.spot_intro q12 q91 3 q4 21 rfl rfl) (Classical.byContradiction q88) q16 (Tropic.Mag.rootMark q12 q18) :); have q183 := (fun (q110 : ¬Tropic.Cmp q12 q18 q90 q14) =>
         have q116 := (Tropic.X.D.small _ true _ true q14 _ (Tropic.X.NF.one q12) q110 :); have q175 := (Tropic.X.D.plus q12 true q90 q68 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q12) q21 q146) q146
         (Tropic.X.D.negate _ _ _ _ _ q116 q117) q172 q174 :); have q181 := (Tropic.X.D.doneNeg q12 true q90 q146 q129 q175 q179 q180 :); (Tropic.Step.prod_nz q12 q3 q13 q90 (@Eq.refl (NSA.Obj.El q2) q90) q99 q106
         (Tropic.Step.sign_zero _ _ q115 q181) :) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q91 4 q90 21 rfl rfl) _ _ (Tropic.spot_intro q12 q91 0 q14 21 rfl rfl) (Classical.byContradiction q183)
         (Tropic.Step.prod_nz q12 q3 q13 q90 rfl q99 q106) (Tropic.Mag.rootMark q12 q18) :); have q185 := (Tropic.Mag.plus _ _ _ _ q109 _ (Tropic.Mag.times _ _ _ _ q184 2) :); have q186 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.times _ _ _ _ q108 2) _ q185 :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q91 0 q14 21 rfl rfl) _ _ (Tropic.spot_intro q12 q91 1 q13 21 rfl rfl) q93 q16 _
         (Tropic.Mag.plus _ _ _ _ q96 _ q186) q187 :); (Tropic.Mag.finish _ _ q188 :)
       exact Classical.byContradiction q189)
    · nlinarith only [sq_nonneg (point G (level w) - jog (notch w)),
        show jog (notch w)^2 ≤ 1 by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 _ _ _ _ _ _ _ _
                                     let q2 := jog (notch w)
                                     let q3 := q2 ^ 2
                                     have q4 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                     let q7 := Q 507000000
                                     let q8 := Tropic.Step.one q6
                                     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q4)
                                     have q10 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                     let q11 := K⁻¹
                                     let q12 := Tropic.Op.sub q6 q2 q11
                                     let q13 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3)
                                       fun h => q11) (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 q3 q8) fun h => q12)) }
                                     have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q13 0 q8 21 rfl rfl)
                                     let q15 := Tropic.Step.two q6
                                     have q16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q14) 3
                                     have q19 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 0 q8 21 rfl rfl) q3 _
                                       (Tropic.spot_intro q6 q13 3 q3 21 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                     have q35 := fun (q31 : Tropic.Good q6 false false q7) => have q32 := (Iff.mpr (Tropic.Step.inv_good q6 q7 q11 rfl false false) q31 :); have q33 := (Iff.mp (Tropic.Step.inv_good q6 q7 q11 rfl true true)
                                       (Tropic.Step.of_zero q6 q11 true q32) :); (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) q33 :)
                                     have q36 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q13 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 q11 21 rfl rfl) rfl q35
                                     have q37 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q36)
                                     have q39 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q6 q13 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q7 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                                     have q43 := @Iff.mp _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q2 q11) (And.right (jog_range (notch w)))
                                     have q44 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q13 6 q12 21 rfl rfl) q43
                                     have q55 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q7 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                     have q56 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))
                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 4)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.times
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) 2))))) 21 rfl rfl
                                     have q58 := fun (q1 : ¬q3 ≤ 1) => have q23 := (fun (q21 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q8) (@Tropic.Step.sign_cover q6 _ q21)) :);
                                       have q24 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q6 q13 5 _ 21 rfl rfl) (Classical.byContradiction q23) :); have q27 := (fun (q18 : ¬Tropic.Cmp q6 q15 q8 q3) =>
                                       have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 3 q3 21 rfl rfl) q18 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q20
                                       (Tropic.Pack.spot (Nat.pow 21 5)) q24 :); (Tropic.Lin.finish q6 q13 true q8 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q6 q13 0 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q25) 0 (@Tropic.checked q6 q13 _ 21 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q29 := (fun
                                       (q17 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q10 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 1 rfl) q17) :);
                                       have q30 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q13 2 q2 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q3 21 rfl rfl) _ rfl q29 :); have q38 := (Tropic.Mag.plus _ _ _ _
                                       (Tropic.Mag.ofUnit _ _ q15 _ q30) _ (Tropic.Mag.times _ _ _ _ q37 2) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q8 21 rfl rfl) _ _
                                       (Tropic.spot_intro q6 q13 3 q3 21 rfl rfl) (Classical.byContradiction q27) q10 (Tropic.Mag.rootMark q6 q15) :); have q49 := (fun (q47 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_link _ _ _ _
                                       (Classical.byContradiction q27) q10 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 1 rfl) (@Tropic.Step.sign_zero q6 q2 (@And.left _ _ (jog_range (notch w))) q47)) :); have q51 := (fun
                                       (q41 : ¬Tropic.Cmp q6 q15 q2 q11) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 4 q11 21 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 21 4))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q2 _
                                       (@Tropic.Lin.radd q6 q13 q12 _ (@Tropic.spot_intro q6 q13 6 q12 21 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 4 q11 21 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 2 q2 21 rfl rfl)
                                       (@Tropic.Op.subRow q6 q2 q11))) _ q45 :); (Tropic.Lin.finish q6 q13 true q2 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q6 q13 2 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) q46 0 (@Tropic.checked q6 q13 _ 21 rfl rfl) q49 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                                       (Tropic.spot_intro q6 q13 2 q2 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 q11 21 rfl rfl) (Classical.byContradiction q51) q29 (Tropic.Mag.rootMark q6 q15) :);
                                       have q53 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.times _ _ _ _ q52 2) :); have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q38) _ (Tropic.Mag.plus _ _ _ _ q39 _ q53) :);
                                       have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q7 21 rfl rfl) q55 q10 _ q54 q56 :); (Tropic.Mag.finish _ _ q57 :)
                                     exact Classical.byContradiction q58)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   have q11 := @Scale.instIsStrictOrderedRingR G
   let q12 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q11 }
   let q13 := Tropic.Step.one q12
   have q15 := fun (q10 : Tropic.Good q12 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   have q16 := Ray.Mild.near a (@pole_near _ qi1 _ _ _ _ qi2 qi3 qi4 pos z)
   let q18 := Tropic.Step.two q12
   let q19 := Ray.energy (stepRay z s)
   let q20 := Ray.energy (pole z) + 1
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q22 := 2 * q20
   let q23 := Tropic.Op.sub q12 q19 q22
   let q24 : (Tropic.Basis q12) := { base := 19, env := Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q13) (Tropic.fork q12 1 (fun h => q19) fun h => Ray.energy (pole z))) (Tropic.fork q12 3 (fun h => q20) (Tropic.fork q12 4 (fun h => q22)
     fun h => q23)) }
   have q25 := Tropic.Op.scaleMul q12 2 q20 q22 1 2 rfl (Tropic.Op.castRow q12 2)
   have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q24 4 q22 19 rfl rfl) _ _ (Tropic.spot_intro q12 q24 3 q20 19 rfl rfl) _ _ q25
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q24 5 q23 19 rfl rfl) _ _ (Tropic.spot_intro q12 q24 4 q22 19 rfl rfl) _ _ (Tropic.spot_intro q12 q24 1 q19 19 rfl rfl) (Tropic.Op.subRow q12 q19 q22)
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 _ _ (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 2 _ 19 rfl rfl) q13 _ (@Tropic.spot_intro q12 _ 0 q13 19 rfl rfl) _ _
     (@Tropic.spot_intro q12 _ 3 _ 19 rfl rfl) rfl) 2) _ q28
   let q31 := Scale.res G (Q 509100000)
   have q33 := Tropic.checked q12 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
   have q38 := Tropic.Lin.ofZero _ _ true q19 _ q29
   have q39 := Tropic.spot_intro q12 q24 2 (Ray.energy (pole z)) 19 rfl rfl
   have q42 := @Iff.mp _ (Tropic.Good q12 true true q23) (Tropic.Op.leSub q12 q19 q22) h
   have q43 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q12 q24 5 q23 19 rfl rfl) q42
   have q47 := @Ray.energy_nonneg G κ C (Tray.lab (tray z)) (stepRay z s)
   have q55 := Tropic.checked q12 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
   have q57 := fun (q1 : ¬Ray.Mild (pearl G) (stepRay z s)) => have q35 := (fun (q30 : Tropic.Cmp q12 q18 q19 q13) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 1 q19 19 rfl rfl) _ _
     (Tropic.spot_intro q12 q24 0 q13 19 rfl rfl) q30 (Tropic.Step.cmp_z q12 q31 q19 q13 q1) (Tropic.Mag.twoMark q12 q31) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 0 q13 19 rfl rfl) _ _
     (Tropic.spot_intro q12 q24 1 q19 19 rfl rfl) q1 q15 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall q12 q24 true q19 true q13 (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.spot_intro q12 q24 0 q13 19 rfl rfl) q35 :); have q37 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q36 2 :); have q49 := (fun (q46 : Tropic.Good q12 true true q19) =>
     Tropic.Step.cmp_z q12 q31 q19 q13 q1 (Tropic.Step.sign_zero q12 q19 q47 q46) :); have q51 := (fun (q17 : ¬Tropic.Cmp q12 q18 q19 (Ray.energy (pole z))) => have q40 := (Tropic.Lin.ofSmall q12 q24 true q19 true (Ray.energy (pole z))
     (Tropic.Pack.spot (Nat.pow 19 2)) q39 q17 :); have q41 := (Tropic.Lin.times q12 q24 true q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q40 2 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ q41 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q38 _ q37) _ q44 :); (Tropic.Lin.finish q12 q24 true q19 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q12 _ 1 q19 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q45 0 (@Tropic.checked q12 q24 _ 19 rfl rfl) q49 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q51) (Tropic.Step.cmp_z q12 q31 q19 q13 q1) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q12 q24 0 q13 19 rfl rfl) q16 q52 (Tropic.Mag.rootMark q12 q31) :);
     have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 1 q19 19 rfl rfl) _ _ q39 (Classical.byContradiction q51) (Tropic.Step.cmp_z q12 q31 q19 q13 q1) (Tropic.Mag.twoMark q12 q31) :);
     have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 0 q13 19 rfl rfl) _ _ (Tropic.spot_intro q12 q24 1 q19 19 rfl rfl) q1 q15 _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) q55 :); (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

variable (U V : z.tray.lab.Ray)

theorem step_pair (s) : U.pair (V + z.stepRay s) =
    U.pair V + U.pair (z.stepRay s) := by
  (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Flag.pair (U.val w) (V.val w + Obj.const (Sector.obj (piece z w)) (offset G s (level w) (notch w)) (offset_m s (level w) (notch w))) = Flag.pair (U.val w) (V.val w) + Flag.pair (U.val w)
     (Obj.const (Sector.obj (piece z w)) (offset G s (level w) (notch w)) (offset_m s (level w) (notch w))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
      have q3 := @instHFiniteProdObj _ _ qi3 q2
      have q4 := @testable_prod _ _ instTestableLevel instTestableJog
      have q5 := @testable_prod _ _ qi4 (@testable_prod _ _ instTestableThrow q4)
      have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
      have q8 := @instNonemptyElProdObj _ _ qi5 q7
      have q9 := @Ray.stat_pair G κ C (Tray.lab (tray z)) U (V + stepRay z s)
      have q10 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), Flag.pair (U.val w) ((V + stepRay z s).val w) = Flag.pair (U.val w) (V.val w) + Flag.pair (U.val w) ((stepRay z s).val w)) q0
      exact Stat.same q9 (@Stat.add G κ C _ _ _ _ _ (@Ray.stat_pair G κ C _ U V) (@Ray.stat_pair G κ C _ U _)) q10)); intro w; 
                             (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                (fixed ℝ)) _ x (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ y (offset G s (level w) (notch w)))) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                (fixed ℝ)) _ (x * y) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (offset G s (level w) (notch w)))) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2 qi3 qi4 qi5
                                 have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                 have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
                                 have q3 := @instHFiniteProdObj _ _ qi3 q2
                                 have q4 := @testable_prod _ _ instTestableLevel instTestableJog
                                 have q5 := @testable_prod _ _ qi4 (@testable_prod _ _ instTestableThrow q4)
                                 have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                 have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
                                 have q8 := @instNonemptyElProdObj _ _ qi5 q7
                                 have q9 := @Stage.Eval.x G κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w))
                                 have q10 := @Stage.Eval.y G κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w))
                                 have q11 := @Stage.Eval.const _ κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w)) _ (@offset_m _ qi1 s (level w) (notch w))
                                 have q12 := Stage.eq (Stage.Eval.pair q9 (Stage.Eval.add q10 q11)) (@Stage.Val.add G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ q9 q10) (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ q9 q11))
                                 exact Stage.finish _ q12 q0)); intros; ring

theorem step_pair' (s) : (V + z.stepRay s).pair U =
    V.pair U + (z.stepRay s).pair U := by
  (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Flag.pair (V.val w + Obj.const (Sector.obj (piece z w)) (offset G s (level w) (notch w)) (offset_m s (level w) (notch w))) (U.val w) = Flag.pair (V.val w) (U.val w) + Flag.pair (Obj.const
     (Sector.obj (piece z w)) (offset G s (level w) (notch w)) (offset_m s (level w) (notch w))) (U.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
      have q3 := @instHFiniteProdObj _ _ qi3 q2
      have q4 := @testable_prod _ _ instTestableLevel instTestableJog
      have q5 := @testable_prod _ _ qi4 (@testable_prod _ _ instTestableThrow q4)
      have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
      have q8 := @instNonemptyElProdObj _ _ qi5 q7
      have q9 := @Ray.stat_pair G κ C (Tray.lab (tray z)) (V + stepRay z s) U
      have q10 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), Flag.pair ((V + stepRay z s).val w) (U.val w) = Flag.pair (V.val w) (U.val w) + Flag.pair ((stepRay z s).val w) (U.val w)) q0
      exact Stat.same q9 (@Stat.add G κ C _ _ _ _ _ (@Ray.stat_pair G κ C _ V U) (@Ray.stat_pair G κ C _ _ U)) q10)); intro w; 
                             (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ y (offset G s (level w) (notch w))) x) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                (fixed ℝ)) _ (y * x) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (offset G s (level w) (notch w)) x)) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2 qi3 qi4 qi5
                                 have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                 have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
                                 have q3 := @instHFiniteProdObj _ _ qi3 q2
                                 have q4 := @testable_prod _ _ instTestableLevel instTestableJog
                                 have q5 := @testable_prod _ _ qi4 (@testable_prod _ _ instTestableThrow q4)
                                 have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                 have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
                                 have q8 := @instNonemptyElProdObj _ _ qi5 q7
                                 have q9 := @Stage.Eval.x G κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w))
                                 have q10 := @Stage.Eval.y G κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w))
                                 have q11 := @Stage.Eval.const _ κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w)) _ (@offset_m _ qi1 s (level w) (notch w))
                                 have q12 := Stage.eq (Stage.Eval.pair (Stage.Eval.add q10 q11) q9) (@Stage.Val.add G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ q10 q9) (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ q11 q9))
                                 exact Stage.finish _ q12 q0)); intros; ring

theorem step_add (s) : (z.stepRay s).pair (U + V) =
    (z.stepRay s).pair U + (z.stepRay s).pair V := by
  (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Flag.pair (Obj.const (Sector.obj (piece z w)) (offset G s (level w) (notch w)) (offset_m s (level w) (notch w))) (U.val w + V.val w) = Flag.pair (Obj.const (Sector.obj (piece z w))
     (offset G s (level w) (notch w)) (offset_m s (level w) (notch w))) (U.val w) + Flag.pair (Obj.const (Sector.obj (piece z w)) (offset G s (level w) (notch w)) (offset_m s (level w) (notch w))) (V.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
      have q3 := @instHFiniteProdObj _ _ qi3 q2
      have q4 := @testable_prod _ _ instTestableLevel instTestableJog
      have q5 := @testable_prod _ _ qi4 (@testable_prod _ _ instTestableThrow q4)
      have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
      have q8 := @instNonemptyElProdObj _ _ qi5 q7
      have q9 := @Ray.stat_pair G κ C (Tray.lab (tray z)) (stepRay z s) (U + V)
      have q10 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), Flag.pair ((stepRay z s).val w) ((U + V).val w) = Flag.pair ((stepRay z s).val w) (U.val w) + Flag.pair ((stepRay z s).val w) (V.val w)) q0
      exact Stat.same q9 (@Stat.add G κ C _ _ _ _ _ (@Ray.stat_pair G κ C _ _ U) (@Ray.stat_pair G κ C _ _ V)) q10)); intro w; 
                             (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                (fixed ℝ)) _ (offset G s (level w) (notch w)) (x + y)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                (fixed ℝ)) _ (offset G s (level w) (notch w)) x) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (offset G s (level w) (notch w)) y)) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2 qi3 qi4 qi5
                                 have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                 have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
                                 have q3 := @instHFiniteProdObj _ _ qi3 q2
                                 have q4 := @testable_prod _ _ instTestableLevel instTestableJog
                                 have q5 := @testable_prod _ _ qi4 (@testable_prod _ _ instTestableThrow q4)
                                 have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                 have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
                                 have q8 := @instNonemptyElProdObj _ _ qi5 q7
                                 have q9 := @Stage.Eval.const _ κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w)) _ (@offset_m _ qi1 s (level w) (notch w))
                                 have q10 := @Stage.Eval.x G κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w))
                                 have q11 := @Stage.Eval.y G κ C ((Tray.lab (tray z)).V w) (U.val w) (V.val w) (stageOf (U.val w) (V.val w))
                                 have q12 := Stage.Val.add (Stage.Eval.pair q9 q10) (Stage.Eval.pair q9 q11)
                                 have q13 := Stage.eq (Stage.Eval.pair q9 (Stage.Eval.add q10 q11)) q12
                                 exact Stage.finish _ q13 q0)); intros; ring

theorem step_cancel (s) :
    U.pair (z.stepRay s) + U.pair (z.stepRay (rev s)) = -U.pair z.pole := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), @Eq (Scale.R G) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@Flag.pair G κ C (Sector.obj (piece z w)) (U.val w) (Obj.const (Sector.obj
     (piece z w)) (offset G s (level w) (notch w)) (offset_m s (level w) (notch w)))) (@Flag.pair G κ C (Sector.obj (piece z w)) (U.val w) (Obj.const (Sector.obj (piece z w)) (offset G (rev s) (level w) (notch w)) (offset_m (rev s)
     (level w) (notch w))))) (@Flag.pair G κ C (Sector.obj (piece z w)) (U.val w) (Obj.const (Sector.obj (piece z w)) (point G (level w)) (point_m (level w))))) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
      have q3 := @instHFiniteProdObj _ _ qi2 q2
      have q4 := @testable_prod _ _ instTestableLevel instTestableJog
      have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
      have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
      have q8 := @instNonemptyElProdObj _ _ qi4 q7
      have q9 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), Flag.pair (U.val w) ((stepRay z s).val w) + Flag.pair (U.val w) ((stepRay z (rev s)).val w) + Flag.pair (U.val w) ((pole z).val w) = 0) q0
      exact Stat.same (@Stat.add G κ C _ _ _ _ _ (@Stat.add G κ C _ _ _ _ _ (@Ray.stat_pair G κ C _ U _) (@Ray.stat_pair G κ C _ U _)) (@Ray.stat_pair G κ C _ U _)) (@stat_zero G κ C (Tray.lab (tray z))) q9)); intro w; 
                             (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @Eq (NSA.Obj.El (fixed ℝ)) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (offset G s (level w)
                                (notch w))) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ x (offset G (rev s) (level w) (notch w)))) (x * point G (level w))) 0 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2 qi3 qi4
                                 have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                 have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
                                 have q3 := @instHFiniteProdObj _ _ qi2 q2
                                 have q4 := @testable_prod _ _ instTestableLevel instTestableJog
                                 have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
                                 have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                 have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
                                 have q8 := @instNonemptyElProdObj _ _ qi4 q7
                                 have q9 := @Stage.Eval.x G κ C ((Tray.lab (tray z)).V w) (U.val w) (U.val w) (stageOf (U.val w) (U.val w))
                                 have q10 := @Stage.Eval.const _ κ C ((Tray.lab (tray z)).V w) (U.val w) (U.val w) (stageOf (U.val w) (U.val w)) _ (@offset_m _ qi1 s (level w) (notch w))
                                 have q11 := @Stage.Eval.const _ κ C ((Tray.lab (tray z)).V w) (U.val w) (U.val w) (stageOf (U.val w) (U.val w)) _ (@offset_m _ qi1 (rev s) (level w) (notch w))
                                 have q12 := Stage.Val.add (Stage.Eval.pair q9 q10) (Stage.Eval.pair q9 q11)
                                 have q13 := @Stage.Eval.const _ κ C ((Tray.lab (tray z)).V w) (U.val w) (U.val w) (stageOf (U.val w) (U.val w)) _ (@point_m _ qi1 (level w))
                                 have q14 := @Stage.zero G κ C ((Tray.lab (tray z)).V w) (U.val w) (U.val w) (stageOf (U.val w) (U.val w))
                                 have q15 := Stage.eq (Stage.Val.add q12 (Stage.Eval.pair q9 q13)) q14
                                 exact Stage.finish _ q15 q0))
  intros; rcases signs s with rfl|rfl <;> simp [offset] <;> ring

def launch (r : Reads) (s : Bit) := z.cast r + z.stepRay s

theorem legal_launch : Legal z.launch := by unfold launch; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Ray.legal_add J_1) (Plot.app (legal_cast z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                              (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (legal_stepRay z J_1) ‹Plot x_1›)

theorem launch_mild (r s) : (z.launch r s).Mild (pearl G) :=
  Ray.Mild.add (by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 qi3 qi4
                    have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                    have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
                    have q4 := @instHFiniteProdObj _ _ qi2 q3
                    have q5 := @testable_prod _ _ instTestableLevel instTestableJog
                    have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
                    have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                    have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
                    have q9 := @instNonemptyElProdObj _ _ qi4 q8
                    let q10 := Q 506000000
                    have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                    let q14 := Tropic.Step.one q13
                    have q15 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 510000000 rfl
                    let q16 := Q 509100000
                    have q17 := @Iff.mp _ (¬Tropic.Cmp q13 q16 (Q 510000000) q14) (@Iff.refl _) (Q_gap q15)
                    have q18 := Tropic.Step.cmp_link q13 (Scale.v G) (Q 510000000) q14 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17)
                    let q19 := Scale.R.val (Scale.res G q10)
                    let q20 := q10 - q19
                    let q21 := Tropic.Step.cost q13 q19
                    let q22 := Scale.R.val (Scale.res G q16)
                    let q23 := Ray.energy (cast z r)
                    let q24 := q16 - q22
                    let q25 : (Tropic.Basis q13) := { base := 9, env := Tropic.fork q13 5 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q20) (Tropic.fork q13 1 (fun h => q14) fun h => q21)) (Tropic.fork q13 3 (fun h => q19)
                                                        (Tropic.fork q13 4 (fun h => q16) fun h => Tropic.Step.cost q13 q22))) (Tropic.fork q13 8 (Tropic.fork q13 6 (fun h => q22) (Tropic.fork q13 7 (fun h => Scale.R.val q23) fun h => q10))
                      (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q10) fun h => q24) (Tropic.fork q13 11 (fun h => Q 510000000) fun h => Tropic.Step.cost q13 q16))) }
                    have q26 := Tropic.spot_intro q13 q25 5 (Tropic.Step.cost q13 q22) 9 rfl rfl
                    let q27 := Tropic.Mag.join q13 (Tropic.Mag.join q13 q10 q22) (Scale.v G)
                    have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q27)
                    have q29 := Tropic.Mag.marked _ _ _ _ _ q26 (Tropic.Mag.rightMark _ _ _ _ q28)
                    have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ (@Tropic.spot_intro q13 _ 1 q14 9 rfl rfl))) _ q29
                    have q35 := Tropic.spot_intro q13 q25 11 (Q 510000000) 9 rfl rfl
                    have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ q35 q17 q18 _ (@Tropic.Mag.weak q13 q25 _ _ _ _ q35 q14 _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) (@tall _ qi1)
                      (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rightMark q13 _ q16 _ (@Tropic.Mag.rootMark q13 _))) (@Tropic.checked q13 q25 _ 9 rfl rfl)
                    have q37 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509100000 rfl
                    have q38 := @Iff.mp _ (¬Tropic.Cmp q13 q10 q16 q14) (@Iff.refl _) (Q_gap q37)
                    have q39 := Tropic.spot_intro q13 q25 12 (Tropic.Step.cost q13 q16) 9 rfl rfl
                    have q40 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 q16 (Scale.v G))
                    let q41 := Tropic.Step.two q13
                    have q42 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q13 q16) (Tropic.Step.cmp_z _ _ _ _ q38) q40
                    have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q25 _ q16 _ (@Tropic.spot_intro q13 q25 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q13 _ q16 _ (@Tropic.Mag.rootMark q13 _))) _ q42
                    have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q25 _ _ (@Tropic.Mag.ofOne q13 q25 _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl))) _ q43
                    have q47 := fun (q34 : ¬Tropic.Cmp q13 (Scale.v G) q16 q14) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) q34 q18 _ q44
                      (@Tropic.checked q13 q25 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q45) :)
                    have q48 := Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (Classical.byContradiction q47)
                    have q49 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q24) (@Iff.refl _) q48
                    have q51 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q18
                    have q54 := fun (q33 : Tropic.Promo q13 true q16 q24) => have q50 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q52 := (Tropic.Mag.weak _ _ _ q41 _ _
                      (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 10 q24 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q13 (Scale.v G)) :);
                      have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 10 q24 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) q49 q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q52)
                      (@Tropic.checked q13 q25 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :)
                    have q55 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q25 10 q24 9 rfl rfl) q54
                    have q59 := fun (q31 : ¬Tropic.Promo q13 true q16 q22) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q25 6 q22 9 rfl rfl) q31 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 9 6))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q25 _ q16 _ (@Tropic.Lin.radd q13 q25 q24 _
                      (@Tropic.spot_intro q13 q25 10 q24 9 rfl rfl) q22 _ (Tropic.spot_intro q13 q25 6 q22 9 rfl rfl) q16 _ (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) (@Tropic.Op.subRow q13 q16 q22))) _ q56 :);
                      (Tropic.Lin.finish q13 q25 true q16 true (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10))
                         (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 9 10))))) q57 0 (@Tropic.checked q13 q25 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q13 _ q16) (@And.left _ _ (@Q_large _))) :)
                    have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                    have q61 := Tropic.Step.cmp_link _ q41 _ _ q60 (Tropic.Step.cmp_z _ _ _ _ q38)
                    have q62 := Tropic.Mag.weak q13 q25 q27 q41 q22 (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.spot_intro q13 q25 6 q22 9 rfl rfl) (Tropic.Step.cost q13 q22) (Tropic.Pack.spot (Nat.pow 9 5)) q26
                      (Tropic.Step.cost_lb q13 q22) q61 (Tropic.Mag.twoMark q13 q27)
                    have q63 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 6 q22 9 rfl rfl) q60 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q13 q27)
                    have q64 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q62 _ q63)
                    have q65 := Tropic.checked q13 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                    have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) q38 q18 _ q64 q65
                    have q67 := Tropic.spot_intro q13 q25 7 (Scale.R.val q23) 9 rfl rfl
                    have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl)
                    have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q25 9 _ 9 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q28)
                    have q76 := fun (q74 : Tropic.Good q13 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q13 true true q10) (Tropic.Op.ltNot q13 (Tropic.Step.zero q13) q10) (@And.left _ _ (@Q_large _))
                      (Tropic.Step.of_zero q13 q10 true q74)
                    have q77 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q13 q25 8 q10 9 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q13 q10) q76 (Tropic.Mag.twoMark q13 q27)
                    have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q72) _ (Tropic.Mag.plus _ _ _ _ q73 _ q77)
                    have q85 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q13 q25 _ (@Tropic.Lin.radd q13 q25 q20 _ (@Tropic.spot_intro q13 q25 0 q20 9 rfl rfl) q19 _ (Tropic.spot_intro q13 q25 3 q19 9 rfl rfl) q10 _
                      (Tropic.spot_intro q13 q25 8 q10 9 rfl rfl) (@Tropic.Op.subRow q13 q10 q19)))
                    have q88 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q72)
                    have q91 := fun (q89 : Tropic.Good q13 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q89)
                    have q94 := @Iff.mp _ (Tropic.Cmp q13 q19 (Scale.R.val q23) q14) (@RTrop.grow G (nGoal G) q23 1) (@cast_mild _ qi1 _ _ _ _ qi2 qi3 qi4 pos z r)
                    have q98 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 q22 q10)
                    have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q25 _ _ q72) _ (@Tropic.Mag.marked q13 q25 _ q22 _ q26 (@Tropic.Mag.leftMark q13 _ q22 q10 (@Tropic.Mag.rootMark q13 _)))
                    have q106 := Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.plus q13 q25 _ _ (@Tropic.Mag.weak q13 q25 _ q41 q22 _ (Tropic.spot_intro q13 q25 6 q22 9 rfl rfl) _ _ q26 (Tropic.Step.cost_lb q13 q22) q61 q98) _
                      (@Tropic.Mag.weak q13 q25 _ q41 q16 _ (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) q22 _ (Tropic.spot_intro q13 q25 6 q22 9 rfl rfl) q60 (Tropic.Step.cmp_z _ _ _ _ q38) q98))
                    have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 4 q16 9 rfl rfl) q38 q18 _ q106 q65
                    have q118 := fun (q1 : ¬Ray.Mild (pearl G) (cast z r)) => have q69 := (fun (q68 : Tropic.Cmp q13 q22 (Scale.R.val q23) q14) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ q23 _) q68) :);
                      have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) (@Scale.R.mod G q23) (Tropic.Step.cmp_z _ _ _ _ q69) (@Tropic.Mag.rightMark q13 q27 _ _ (Tropic.Mag.rootMark q13 q27)) :);
                      have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ q67 q69 q18 _ q70 (@Tropic.checked q13 q25 _ 9 rfl rfl) :); have q81 := (fun (q11 : ¬Tropic.Cmp q13 (Scale.v G) q10 q14) =>
                      have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 8 q10 9 rfl rfl) q11 q18 _ q78 (@Tropic.checked q13 q25 _ 9 rfl rfl) :);
                      have q80 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q71) q79 :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q81) :);
                      have q83 := (@Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q20) (@Iff.refl _) q82 :); have q97 := (fun (q87 : Tropic.Cmp q13 q41 q21 q14) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q13 q25 2 q21 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) q87 q91 (Tropic.Mag.twoMark q13 q22) :); have q93 := (Tropic.Mag.forceMark _ _ _ _ _
                      (Tropic.spot_intro q13 q25 2 q21 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q88 _ q92) (@Tropic.checked q13 q25 _ 9 rfl rfl) :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _
                      (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) q94 (Tropic.Step.cmp_z _ _ _ _ q69) q93 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ q67 q69 q18 _ q95
                      (@Tropic.checked q13 q25 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q99 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q13 q25 2 q21 9 rfl rfl) _ _ (Tropic.spot_intro q13 q25 3 q19 9 rfl rfl)
                      (Tropic.Step.cost_ub _ _ q97) q91 q98 :); have q100 := (Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.marked q13 q25 _ q10 _ (@Tropic.spot_intro q13 q25 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q13 _ q22 q10
                      (@Tropic.Mag.rootMark q13 _))) :); have q109 := (fun (q86 : Tropic.Cmp q13 q41 q19 q10) => have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.plus q13 q25 _ _ (@Tropic.Mag.weak q13 q25 _ q41 q10 _
                      (Tropic.spot_intro q13 q25 8 q10 9 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q13 q10) q76 q98) _ (@Tropic.Mag.weak q13 q25 _ q41 q19 _
                      (Tropic.spot_intro q13 q25 3 q19 9 rfl rfl) q10 _ (Tropic.spot_intro q13 q25 8 q10 9 rfl rfl) q86 (@Tropic.Step.cmp_link q13 q41 q21 q19 (Tropic.Step.cost_ub _ _ q97) q91) q98)) :);
                      have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q25 2 q21 9 rfl rfl) _ q101 (@Tropic.checked q13 q25 _ 9 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _
                      (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) q94 (Tropic.Step.cmp_z _ _ _ _ q69) q102 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q14 9 rfl rfl) _ _ q67 q69 q18 _ q103
                      (@Tropic.checked q13 q25 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q104 q107) :) :); have q110 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q13 q25 8 q10 9 rfl rfl) q109 :);
                      have q113 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.cost_ub _ _ q97) q91 :); have q115 := (fun (q84 : ¬Tropic.Cmp q13 q41 q19 q20) => have q111 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                      (Tropic.spot_intro q13 q25 0 q20 9 rfl rfl) q84 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q110 (Tropic.Pack.spot (Nat.pow 9 0)) q111 :);
                      (Tropic.Lin.finish q13 q25 false q19 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q13 q25 3 q19 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Pack.spot (Nat.pow 9 0))))
                      (Tropic.Lin.plus _ _ _ _ _ q85 _ q112) 0 (@Tropic.checked q13 q25 _ 9 rfl rfl) q113 :) :); have q116 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q113 :);
                      have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q83 q116 _ (@Tropic.Mag.plus q13 q25 _ _ (@Tropic.Mag.plus q13 q25 _ _
                      (@Tropic.Mag.ofUnit q13 q25 _ _ (Tropic.Mag.negUnit _ _ _ q72)) _ (@Tropic.Mag.scaleLB q13 q25 _ q19 _ (Tropic.spot_intro q13 q25 2 q21 9 rfl rfl))) _ (@Tropic.Mag.plus q13 q25 _ _ (@Tropic.Mag.weak q13 q25 _ q41 q21 _
                      (Tropic.spot_intro q13 q25 2 q21 9 rfl rfl) q19 _ (Tropic.spot_intro q13 q25 3 q19 9 rfl rfl) (Tropic.Step.cost_ub _ _ q97) q91 (Tropic.Mag.twoMark q13 (Scale.v G))) _ (@Tropic.Mag.weak q13 q25 _ q41 q19 _
                      (Tropic.spot_intro q13 q25 3 q19 9 rfl rfl) q20 _ (Tropic.spot_intro q13 q25 0 q20 9 rfl rfl) (Classical.byContradiction q115) q113 (Tropic.Mag.twoMark q13 (Scale.v G))))) (@Tropic.checked q13 q25 _ 9 rfl rfl) :);
                      (Tropic.Mag.finish _ _ q117 :)
                    exact Classical.byContradiction q118)) (z.step_mild s)

/-- Pairing linearity from quad flatness at antipodes
(`Thin.pair`); scalar shifts are central. -/
theorem launch_pair (t u r) :
    (z.launch t u).pair (z.cast r) + (z.launch t u).pair (z.cast (oppSet r))
      =ₐ[pearl G] (z.launch t u).pair z.pole := by
  have p := (z.cast_thin (rect_oppSet r t)).pair
  have h := (z.cast_opp r).pair_r (z.launch_mild t u)
  simp only [launch,step_pair',step_add] at h ⊢
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := cast z t
   let q11 := Ray.pair q10 (cast z r)
   let q12 := stepRay z u
   let q13 := Ray.pair q12 (cast z r)
   let q14 := q11 + q13
   have q15 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
   let q16 := cast z (oppSet r)
   let q17 := Ray.pair q10 q16
   let q18 := Ray.pair q12 q16
   let q19 := q17 + q18
   let q20 := q14 + q19
   let q21 := Ray.pair q10 (pole z) + Ray.pair q12 (pole z)
   have q23 := @Scale.instIsStrictOrderedRingR G
   let q24 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q23 }
   let q25 := Tropic.Step.two q24
   let q26 := q20 - q21
   let q27 := Ray.pair q10 (cast z r + q16)
   let q28 := q13 + q18
   let q29 := q27 + q28
   let q30 := q29 - q21
   let q31 := Tropic.Step.one q24
   let q32 := q27 - (q11 + q17)
   let q33 : (Tropic.Basis q24) := { base := 31, env := Tropic.fork q24 7 (Tropic.fork q24 3 (Tropic.fork q24 1 (Tropic.fork q24 0 (fun h => q30) fun h => q31) (Tropic.fork q24 2 (fun h => q26) fun h => q11)) (Tropic.fork q24 5
                                       (Tropic.fork q24 4 (fun h => q13) fun h => q14) (Tropic.fork q24 6 (fun h => q17) fun h => q18))) (Tropic.fork q24 11 (Tropic.fork q24 9 (Tropic.fork q24 8 (fun h => q19) fun h => q20)
     (Tropic.fork q24 10 (fun h => q21) fun h => q11 + q17)) (Tropic.fork q24 13 (Tropic.fork q24 12 (fun h => q32) fun h => q27) (Tropic.fork q24 14 (fun h => q28) fun h => q29))) }
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q33 3 q11 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 4 q13 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 5 q14 31 rfl rfl) (@Eq.refl (Scale.R G) q14)
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q33 6 q17 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 7 q18 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 8 q19 31 rfl rfl) (@Eq.refl (Scale.R G) q19)
   have q36 := Tropic.Lin.rzNeg q24 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) _ q36
   have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q33 2 q26 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 10 q21 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 9 q20 31 rfl rfl) (Tropic.Op.subRow q24 q20 q21)
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q24 q33 _ (@Tropic.Lin.radd q24 q33 q14 _ (Tropic.spot_intro q24 q33 5 q14 31 rfl rfl) q19 _ (Tropic.spot_intro q24 q33 8 q19 31 rfl rfl) q20 _
     (@Tropic.spot_intro q24 q33 9 q20 31 rfl rfl) rfl)) _ q38
   have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q33 4 q13 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 7 q18 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 14 q28 31 rfl rfl) rfl
   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q33 13 q27 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 14 q28 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 15 q29 31 rfl rfl) (@Eq.refl (Scale.R G) q29)
   have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q33 0 q30 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 10 q21 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 15 q29 31 rfl rfl) (Tropic.Op.subRow q24 q29 q21)
   have q43 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzNeg _ _ _ q42)
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q24 q33 _ (@Tropic.Lin.radd q24 q33 q11 _ (Tropic.spot_intro q24 q33 3 q11 31 rfl rfl) q17 _ (Tropic.spot_intro q24 q33 6 q17 31 rfl rfl) _ _
     (@Tropic.spot_intro q24 q33 11 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q24 q33 q32 _ (@Tropic.spot_intro q24 q33 12 q32 31 rfl rfl) _ _ (@Tropic.spot_intro q24 q33 11 _ 31 rfl rfl) q27 _ (@Tropic.spot_intro q24 q33 13 q27 31 rfl rfl)
     (@Tropic.Op.subRow q24 q27 _))) _ (Tropic.Lin.rzPlus _ _ _ q40 _ q43)
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39) _ q44
   let q48 := Scale.res G (Q 509100000)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q24 q48 q31 q30) (@Iff.refl _) h
   have q52 := @Iff.mp _ (¬Tropic.Cmp q24 q48 q31 q32) (@Iff.refl _) p
   have q55 := Tropic.checked q24 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q61 := Tropic.Lin.ofZero _ _ false q26 _ q45
   have q66 := Tropic.checked q24 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q68 := fun (q1 : ¬AlmostEq (pearl G) q20 q21) => have q49 := (fun (q47 : ¬Tropic.Cmp q24 q48 q31 q26) => q1 (@Iff.mpr _ _ (@Iff.refl _) q47) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49)
     (Tropic.Step.cmp_z _ _ _ _ q50) :); have q53 := (Tropic.Mag.weak q24 q33 q48 q48 q31 (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q24 q33 1 q31 31 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.spot_intro q24 q33 2 q26 31 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rootMark q24 q48) :); have q57 := (fun (q46 : Tropic.Cmp q24 q25 q26 q32) =>
     have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q24 q33 2 q26 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 12 q32 31 rfl rfl) q46 q51 (Tropic.Mag.twoMark q24 q48) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q24 q33 12 q32 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 1 q31 31 rfl rfl) q52 (Tropic.Step.cmp_link _ _ _ _ q46 q51) _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) q55 :); (Tropic.Mag.finish _ _ q56 :) :);
     have q58 := (Tropic.Lin.ofSmall q24 q33 false q26 true q32 (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q24 q33 12 q32 31 rfl rfl) q57 :); have q63 := (fun (q22 : ¬Tropic.Cmp q24 q25 q26 q30) =>
     have q59 := (Tropic.Lin.ofSmall q24 q33 false q26 false q30 (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q24 q33 0 q30 31 rfl rfl) q22 :); have q60 := (Tropic.Lin.plus q24 q33 false q26 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 12))) q58 (Tropic.Pack.spot (Nat.pow 31 0)) q59 :); (Tropic.Lin.finish q24 q33 false q26 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q24 _ 2 q26 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
     (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 15))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q60) 0 (@Tropic.checked q24 q33 _ 31 rfl rfl) q51 :) :);
     have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q51 :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q24 q33 2 q26 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 0 q30 31 rfl rfl)
     (Classical.byContradiction q63) q51 (Tropic.Mag.twoMark q24 q48) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q24 q33 0 q30 31 rfl rfl) _ _ (Tropic.spot_intro q24 q33 1 q31 31 rfl rfl) q50 q64 _
     (Tropic.Mag.plus _ _ _ _ q53 _ q65) q66 :); (Tropic.Mag.finish _ _ q67 :)
   exact Classical.byContradiction q68)

/-- Seed splitting (`stepRay` shifts both signs sum to minus pole). -/
theorem launch_split (t u r s) :
    Ray.Splits (pearl G) (z.launch t u) (z.launch r s) (z.launch (oppSet r) (rev s)) := by
  change Ray.Splits _ (z.launch t u) (z.cast r + z.stepRay s) (z.cast (oppSet r) + z.stepRay (rev s))
  rw [Ray.Splits,step_pair,step_pair]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := launch z t u
   let q11 := Ray.pair q10 (stepRay z s)
   let q12 := Ray.pair q10 (cast z r) + q11
   have q13 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
   let q14 := Ray.pair q10 (stepRay z (rev s))
   let q15 := Ray.pair q10 (cast z (oppSet r)) + q14
   let q16 := q12 + q15
   have q18 := @Scale.instIsStrictOrderedRingR G
   let q19 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q18 }
   let q20 := q16 - 0
   let q21 := Ray.pair q10 (pole z)
   let q22 := Ray.pair q10 (cast z r) + Ray.pair q10 (cast z (oppSet r)) - q21
   let q23 := Tropic.Step.one q19
   let q24 := Tropic.Step.zero q19
   let q25 := q11 + q14
   let q26 := -q21
   let q27 := Tropic.Op.sub q19 q25 q26
   let q28 : (Tropic.Basis q19) := { base := 31, env := Tropic.fork q19 7 (Tropic.fork q19 3 (Tropic.fork q19 1 (Tropic.fork q19 0 (fun h => q22) fun h => q23) (Tropic.fork q19 2 (fun h => q20) fun h => Ray.pair q10 (cast z r)))
                                       (Tropic.fork q19 5 (Tropic.fork q19 4 (fun h => q11) fun h => q12) (Tropic.fork q19 6 (fun h => Ray.pair q10 (cast z (oppSet r))) fun h => q14))) (Tropic.fork q19 11 (Tropic.fork q19 9
     (Tropic.fork q19 8 (fun h => q15) fun h => q16) (Tropic.fork q19 10 (fun h => q24) fun h => q25)) (Tropic.fork q19 13 (Tropic.fork q19 12 (fun h => q26) fun h => q21) (Tropic.fork q19 14 (fun h => q27) fun h => Ray.pair q10
     (cast z r) + Ray.pair q10 (cast z (oppSet r))))) }
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q19 q28 5 q12 31 rfl rfl) _ _ (Tropic.spot_intro q19 q28 8 q15 31 rfl rfl) _ _ (Tropic.spot_intro q19 q28 9 q16 31 rfl rfl) (@Eq.refl (Scale.R G) q16)
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q19 q28 2 q20 31 rfl rfl) _ _ (Tropic.spot_intro q19 q28 10 q24 31 rfl rfl) _ _ (Tropic.spot_intro q19 q28 9 q16 31 rfl rfl) (Tropic.Op.subRow q19 q16 q24)
   have q31 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q30)
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q19 _ _ (@Tropic.Lin.radd q19 _ _ _ (@Tropic.spot_intro q19 _ 3 _ 31 rfl rfl) q11 _ (@Tropic.spot_intro q19 _ 4 q11 31 rfl rfl) q12 _
     (@Tropic.spot_intro q19 _ 5 q12 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q19 _ _ _ (@Tropic.spot_intro q19 _ 6 _ 31 rfl rfl) q14 _ (@Tropic.spot_intro q19 _ 7 q14 31 rfl rfl) q15 _ (@Tropic.spot_intro q19 _ 8 q15 31 rfl rfl) rfl)) _ q31
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q19 q28 4 q11 31 rfl rfl) _ _ (Tropic.spot_intro q19 q28 7 q14 31 rfl rfl) _ _ (Tropic.spot_intro q19 q28 11 q25 31 rfl rfl) (@Eq.refl (Scale.R G) q25)
   have q34 := Tropic.Lin.rzNeg q19 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) q33
   have q35 := Tropic.Lin.radd q19 q28 q26 (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q19 q28 12 q26 31 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q19 q28 13 q21 31 rfl rfl) q24 (Tropic.Pack.spot
     (Nat.pow 31 10)) (Tropic.spot_intro q19 q28 10 q24 31 rfl rfl) (Tropic.Op.negRow q19 q21)
   have q36 := Tropic.Lin.rzNeg q19 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) q35
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q19 q28 14 q27 31 rfl rfl) _ _ (Tropic.spot_intro q19 q28 12 q26 31 rfl rfl) _ _ (Tropic.spot_intro q19 q28 11 q25 31 rfl rfl) (Tropic.Op.subRow q19 q25 q26)
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q19 q28 _ (@Tropic.Lin.radd q19 q28 _ _ (@Tropic.spot_intro q19 q28 3 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q19 q28 6 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro q19 q28 15 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.radd q19 q28 q22 _ (@Tropic.spot_intro q19 q28 0 q22 31 rfl rfl) q21 _ (Tropic.spot_intro q19 q28 13 q21 31 rfl rfl) _ _ (@Tropic.spot_intro q19 q28 15 _ 31 rfl rfl)
     (@Tropic.Op.subRow q19 _ q21))
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38)
   have q40 := Tropic.Lin.ofZero _ _ false q20 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q39)
   have q41 := @step_cancel _ qi1 _ _ _ _ qi2 qi3 qi4 pos z q10 s
   have q42 := @Iff.mp _ (Tropic.Good q19 false false q27) (Tropic.Op.eqSub q19 q25 q26) q41
   have q43 := Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q19 q28 14 q27 31 rfl rfl) q42
   let q47 := Scale.res G (Q 509100000)
   have q49 := @launch_pair _ qi1 _ _ _ _ qi2 qi3 qi4 pos z t u r
   have q50 := @Iff.mp _ (¬Tropic.Cmp q19 q47 q23 q22) (@Iff.refl _) q49
   have q57 := Tropic.checked q19 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q59 := fun (q1 : ¬AlmostEq (pearl G) q16 0) => have q48 := (fun (q46 : ¬Tropic.Cmp q19 q47 q23 q20) => q1 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48)
     (Tropic.Step.cmp_z _ _ _ _ q50) :); have q53 := (fun (q17 : ¬Tropic.Cmp q19 (Tropic.Step.two q19) q20 q22) => have q44 := (Tropic.Lin.ofSmall q19 q28 false q20 true q22 (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.spot_intro q19 q28 0 q22 31 rfl rfl) q17 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q44 :);
     (Tropic.Lin.finish q19 q28 false q20 true (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q19 _ 2 q20 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0 (@Tropic.checked q19 q28 _ 31 rfl rfl) q51 :) :); have q54 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q53) q51 :); have q55 := (Tropic.Mag.weak q19 q28 q47 q47 q23 (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q19 q28 1 q23 31 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.spot_intro q19 q28 2 q20 31 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rootMark q19 q47) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q19 q28 2 q20 31 rfl rfl) _ _
     (Tropic.spot_intro q19 q28 0 q22 31 rfl rfl) (Classical.byContradiction q53) q51 (Tropic.Mag.twoMark q19 q47) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q19 q28 0 q22 31 rfl rfl) _ _
     (Tropic.spot_intro q19 q28 1 q23 31 rfl rfl) q50 q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) q57 :); (Tropic.Mag.finish _ _ q58 :)
   exact Classical.byContradiction q59)

/-- Pre-quantization bay. -/
def launchBay : Bay z.tray.lab (pearl G) where
  seed x y := ∃ r s, z.launch r s = x ∧ z.launch (oppSet r) (rev s) = y
  symm := by
    rintro _ _ ⟨r,s,rfl,rfl⟩
    exact ⟨_,_,rfl,by simp⟩
  mild := by
    rintro _ _ ⟨r,s,rfl,rfl⟩
    exact z.launch_mild ..
  splits := by
    rintro _ _ _ _ ⟨t,u,rfl,rfl⟩ ⟨r,s,rfl,rfl⟩
    exact z.launch_split t u r s

theorem launch_beam (r s) :
    z.launchBay.Beam (z.launch r s) (z.launch (oppSet r) (rev s)) :=
  z.launchBay.beam ⟨_,_,rfl,rfl⟩
