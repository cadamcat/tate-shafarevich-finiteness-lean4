-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Plates
variable {plain : Bool} (z : Plates plain)

set_option maxHeartbeats 4000000 in
theorem cold_balance {I : NSA.Obj.{0}} [z.G.Small I]
    (dim : ∀ {x}, z.Width x → (z.V x).dim = z.unit * z.G.res x)
    (band : ∀ {s t x}, z.Live s → t ≤ s → z.Width x →
      (z.res s t).comp (z.ev s x) = z.ev t x)
    (inc : ∀ {s x y}, z.Live s → z.Width x → z.Width y → x ≤ y →
      (z.ev s y).comp (z.vx x y 1) = z.ev s x)
    (balanced : ∀ {x} {s : I → Slot}, z.Width x → Legal s → (∀ i, z.Live (s i)) →
      (∀ i j, i ≠ j → (s i).Apart (s j)) →
      z.G.res x = Scale.sum (fun i => z.G.res (s i).mu) →
      (Hom.pi (fun i => z.ev (s i) x)).Surjective)
    {x} {s : I → Slot} (hx : z.Width x) (leg : Legal s) (live : ∀ i, z.Live (s i))
    (apart : ∀ i j, i ≠ j → (s i).Apart (s j)) :
    (Hom.pi (fun i => z.ev (s i) x)).range.dim =
      z.unit * min (z.G.res x) (Scale.sum (fun i => z.G.res (s i).mu)) := by
  have lm {t : I → Slot} (lt : Legal t) (h : ∀ i, z.Live (t i)) :
      Legal (fun i => z.G.res (t i).mu) :=
    Scale.legal_res_of_mod (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
      (legal_auto Transfer.Prog.empty J) (Plot.app (lt J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
      (lt J) ‹Plot x›))))))) (
                                       fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := z.toParams
                                                    let q3 := q2.toSettings
                                                    let q4 := q3.G
                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                    let q7 := Scale.v q3.u
                                                    let q8 := q3.bar
                                                    let q9 := Tropic.Step.one q6
                                                    have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                    let q11 := Scale.v q3.r
                                                    have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                    let q14 := Slot.t (t i)
                                                    let q15 := Tropic.Step.zero q6
                                                    have q17 := fun (q13 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos (t i))
                                                      (Tropic.Step.of_zero q6 q14 true q13)
                                                    let q19 := HB.ell (Slot.I (t i))
                                                    have q21 := fun (q18 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (t i)))
                                                      (Tropic.Step.of_zero q6 q19 true q18)
                                                    have q22 := Tropic.Step.prod_nz q6 q14 q19 (q14 * Slot.ell (t i)) rfl q17 q21
                                                    let q23 := Params.slotCap q2
                                                    let q24 := Params.floorWide q2
                                                    let q25 := Scale.v (Params.d q2)
                                                    let q26 := Scale.v q3.h
                                                    let q27 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q14 * Slot.ell (t i)) (Tropic.fork q6 2
                                                                                       (fun h => q14) fun h => q19)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q23) fun h => q23) (Tropic.fork q6 6 (fun h => q24)
                                                                                       fun h => Tropic.Step.cost q6 q24))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q25) fun h => Tropic.Step.cost q6 q25)
                                                      (Tropic.fork q6 10 (fun h => q8) fun h => q26)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q26) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h =>
                                                      Tropic.Step.cost q6 (Scale.v q4)) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q14 q23) fun h => Tropic.Op.sub q6 q9 q19)))) }
                                                    have q28 := Tropic.spot_intro q6 q27 1 (q14 * Slot.ell (t i)) 13 rfl rfl
                                                    have q29 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (q14 * Slot.ell (t i))
                                                    have q30 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) _ _ q28 q29 q22
                                                    have q31 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26) _ q30
                                                    have q32 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26)
                                                    have q33 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
                                                    have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                    have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q34)
                                                    have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                    let q37 := Tropic.Step.two q6
                                                    have q38 := Tropic.spot_intro q6 q27 4 (Tropic.Step.cost q6 q23) 13 rfl rfl
                                                    have q39 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26)
                                                    have q40 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q36) q39
                                                    have q43 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q14 q23)) (Tropic.Op.leSub q6 q14 q23) (And.right (And.right (h i)))
                                                    have q44 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q27 15 _ 13 rfl rfl) q43
                                                    have q48 := fun (q41 : ¬Tropic.Promo q6 true q14 q23) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q41 :);
                                                      have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q44 :);
                                                      have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q27 _ q14 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 15 _ 13 rfl rfl) q23 _
                                                      (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) (@Tropic.Op.subRow q6 q14 q23))) _ q45 :);
                                                      (Tropic.Lin.finish q6 q27 true q14 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q46 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos (t i))) :)
                                                    have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                                    have q50 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q49 q17 q39
                                                    have q52 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) q19 _
                                                      (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q19)))
                                                    have q56 := fun (q54 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q9) (Slot.ell_lt (t i)) (@Iff.mpr _ _
                                                      (@Tropic.Op.leSub q6 q9 q19) (@Tropic.Step.sign_cover q6 _ q54))
                                                    have q57 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) (Classical.byContradiction q56)
                                                    have q60 := fun (q51 : ¬Tropic.Cmp q6 q37 q19 q9) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) q51 :);
                                                      have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q53 (Tropic.Pack.spot (Nat.pow 13 16)) q57 :);
                                                      (Tropic.Lin.finish q6 q27 true q19 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _
                                                      (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (t i)))) :)
                                                    have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (Classical.byContradiction q60) q21 q39
                                                    have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
                                                    have q63 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q35) _ q62
                                                    have q64 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                    have q66 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q24 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                    have q67 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                    have q68 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 6 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q24)
                                                      (Tropic.Step.cmp_z _ _ _ _ q67) q39
                                                    have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q27 _ q24 _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q24
                                                      (Tropic.Mag.leftMark _ _ _ _ q33))) _ q68
                                                    have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl))) _ q69
                                                    have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 6 q24 13 rfl rfl) q66 q12 _ q70 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q25 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                    have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl))) _ (@Tropic.Mag.plus q6 q27 _ _
                                                      (@Tropic.Mag.marked q6 q27 _ q25 _ (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q25 q33)) _ (@Tropic.Mag.weak q6 q27 _ q37 q25 _
                                                      (Tropic.spot_intro q6 q27 8 q25 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q25) (@Tropic.Step.cmp_z q6 q24 q25 q9 q72) q39))
                                                    have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q25 13 rfl rfl) q72 q12 _ q73 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (@Params.gaps_d q2))) q12 _ (@Tropic.Mag.weak q6 q27 _ q11 q8 _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@And.right _ _
                                                      (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q32))) (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q77 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                    have q78 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q26 q9) (@Iff.refl _) (And.left (And.right q77))
                                                    have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl))) _ (@Tropic.Mag.plus q6 q27 _ _
                                                      (@Tropic.Mag.marked q6 q27 _ q26 _ (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q26 q32)) _ (@Tropic.Mag.weak q6 q27 _ q37 q26 _
                                                      (Tropic.spot_intro q6 q27 11 q26 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q26) (@Tropic.Step.cmp_z q6 q11 q26 q9 q78) q39))
                                                    have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 11 q26 13 rfl rfl) q78 q12 _ q79 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q82 := Tropic.Mag.weak _ _ _ q37 _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                      (@Tropic.Step.cmp_z q6 q26 _ q9 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q77)))) q39
                                                    have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q27 _ _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q23 q34)) _ q82
                                                    have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl))) _ q83
                                                    have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (And.right q77))) q12 _ q84 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q87 := fun (q1 : ¬Scale.Mod q4 (Slot.mu (t i))) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ q28 q1 q12 _ q63 q64 :);
                                                      have q75 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q71) q74 :); have q81 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q76) q80 :);
                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q85) :)
                                                    exact Classical.byContradiction q87))
  have volume {t : I → Slot} (lt : Legal t) (h : ∀ i, z.Live (t i)) :
      (Πₕ i, z.X (t i)).dim = z.unit * Scale.sum (fun i => z.G.res (t i).mu) := by
    rw [dim_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (lt J) ‹Plot x›)) (fun i => z.X (t i)), ← Scale.sum_mul _ (lm lt h)]
    exact congrArg Scale.sum (funext (fun i => dim (h i).mu))
  have n := Scale.sum_nonneg (lm leg live) (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := z.toParams
                                                         let q3 := q2.toSettings
                                                         let q4 := q3.G
                                                         let q5 := Scale.res q4 (Slot.mu (s i))
                                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                         let q9 := Scale.v q4
                                                         let q10 := Slot.t (s i)
                                                         let q11 := q10 * Slot.ell (s i)
                                                         let q12 := Tropic.Step.one q8
                                                         let q13 := Scale.v q3.u
                                                         let q14 := q3.bar
                                                         have q15 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                         let q16 := Scale.v q3.r
                                                         have q17 := Tropic.Step.cmp_link q8 q16 q14 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                         let q19 := Tropic.Step.zero q8
                                                         have q21 := fun (q18 : Tropic.Good q8 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q19 q10) (Slot.t_pos (s i))
                                                           (Tropic.Step.of_zero q8 q10 true q18)
                                                         let q23 := HB.ell (Slot.I (s i))
                                                         have q25 := fun (q22 : Tropic.Good q8 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q8 true true q23) (Tropic.Op.ltNot q8 q19 q23) (HB.ell_pos (Slot.I (s i)))
                                                           (Tropic.Step.of_zero q8 q23 true q22)
                                                         let q26 := Scale.R.val q5
                                                         let q27 := Slot.mu (s i) - q26
                                                         let q28 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q26
                                                         let q29 := Params.slotCap q2
                                                         let q30 := Params.floorWide q2
                                                         let q31 := Scale.v (Params.d q2)
                                                         let q32 := Scale.v q3.h
                                                         have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q34 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 12 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q27) (Tropic.fork q8 1 (fun h => q12) fun h =>
                                                                                            q28)) (Tropic.fork q8 3 (fun h => q26) (Tropic.fork q8 4 (fun h => Tropic.Op.sub q8 q10 q29) fun h => q29))) (Tropic.fork q8 8 (Tropic.fork q8 6
                                                                                            (fun h => q10) (Tropic.fork q8 7 (fun h => q11) fun h => q23)) (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 q29) fun h =>
                                                                                            Scale.v (Scale.of 2 Scale.instBot._proof_1)) (Tropic.fork q8 11 (fun h => q30) fun h => Tropic.Step.cost q8 q30)))) (Tropic.fork q8 18
                                                           (Tropic.fork q8 15 (Tropic.fork q8 13 (fun h => q31) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8 q31) fun h => q14)) (Tropic.fork q8 16 (fun h => q32) (Tropic.fork q8 17
                                                           (fun h => Tropic.Step.cost q8 q32) fun h => q9))) (Tropic.fork q8 21 (Tropic.fork q8 19 (fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 20 (fun h => 2) fun h =>
                                                           Tropic.Op.sub q8 q12 q23)) (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => Tropic.Op.sub q8 (Scale.v ⊥) 2) fun h => Scale.v ⊥) (Tropic.fork q8 24 (fun h => Tropic.Op.sub q8
                                                           (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => q19)))) }
                                                         have q35 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q34 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 8 q23 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 7 q11 23 rfl rfl)
                                                           (@Eq.refl (Hy ℝ) q11) (Tropic.Step.prod_nz q8 q10 q23 q11 rfl q21 q25)
                                                         have q36 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q9 q29) q30) q31) q16) q32) _ q35
                                                         have q37 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q9 q29) q30) q31) q16) q32)
                                                         have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q37)
                                                         have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
                                                         have q40 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q34 9 _ 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q39)
                                                         have q41 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q29 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                         let q42 := Tropic.Step.two q8
                                                         have q43 := Tropic.spot_intro q8 q34 9 (Tropic.Step.cost q8 q29) 23 rfl rfl
                                                         have q44 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q9 q29) q30) q31) q16) q32)
                                                         have q45 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q34 5 q29 23 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q8 q29) (Tropic.Step.cmp_z _ _ _ _ q41) q44
                                                         have q46 := Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q40 _ q45)
                                                         have q47 := Tropic.spot_intro q8 q34 10 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                                         have q49 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q34 20 2 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
                                                         have q50 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q34 _ (@Tropic.Lin.radd q8 q34 _ _ (@Tropic.spot_intro q8 q34 21 _ 23 rfl rfl) q23 _
                                                           (Tropic.spot_intro q8 q34 8 q23 23 rfl rfl) q12 _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) (@Tropic.Op.subRow q8 q12 q23))) 2
                                                         have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q34 _ (@Tropic.Lin.radd q8 q34 _ _ (@Tropic.spot_intro q8 q34 22 _ 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q8 q34 20 2 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q34 23 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q34 _ _
                                                           (@Tropic.spot_intro q8 q34 24 _ 23 rfl rfl) _ _ q47 _ _ (@Tropic.spot_intro q8 q34 23 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                                         have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50) _ q51
                                                         have q55 := fun (q53 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q12 q23)) => @Iff.mp (q23 < 1) _ (Tropic.Op.ltNot q8 q23 q12) (Slot.ell_lt (s i)) (@Iff.mpr _ _
                                                           (@Tropic.Op.leSub q8 q12 q23) (@Tropic.Step.sign_cover q8 _ q53))
                                                         have q56 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q8 q34 21 _ 23 rfl rfl) (Classical.byContradiction q55)
                                                         have q57 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 21)) q56 2
                                                         have q58 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q52) _ q57
                                                         have q59 := Tropic.spot_intro q8 q34 22 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 23 rfl rfl
                                                         have q60 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
                                                         have q61 := Tropic.spot_intro q8 q34 24 (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                                         have q62 := Tropic.Op.eqSub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                         have q63 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q62 rfl
                                                         have q64 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ q61 (Tropic.Step.of_zero _ _ true q63)
                                                         have q68 := fun (q48 : ¬Tropic.Promo q8 true q23 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q47 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                           (Nat.pow 23 22)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q59 q60) _ q65 :);
                                                           (Tropic.Lin.finish q8 q34 true q23 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q8 q34 8 q23 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))
                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 20)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 21)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q66) 1
                                                              (@Tropic.checked q8 q34 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q19 q23) (HB.ell_pos (Slot.I (s i)))) :)
                                                         have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
                                                         have q70 := Tropic.Mag.weak _ _ _ q42 _ _ q47 _ _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                           (Tropic.Step.cmp_link _ q42 _ _ q69 q25) q44
                                                         have q73 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q10 q29)) (Tropic.Op.leSub q8 q10 q29) (And.right (And.right (live i)))
                                                         have q74 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q8 q34 4 _ 23 rfl rfl) q73
                                                         have q78 := fun (q71 : ¬Tropic.Cmp q8 q42 q10 q29) => have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q34 5 q29 23 rfl rfl) q71 :);
                                                           have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q74 :);
                                                           have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q34 _ q10 _ (@Tropic.Lin.radd q8 q34 _ _ (@Tropic.spot_intro q8 q34 4 _ 23 rfl rfl) q29 _
                                                           (Tropic.spot_intro q8 q34 5 q29 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q34 6 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q29))) _ q75 :);
                                                           (Tropic.Lin.finish q8 q34 true q10 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q8 q34 6 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) q76 0 (@Tropic.checked q8 q34 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q19 q10) (Slot.t_pos
                                                           (s i))) :)
                                                         have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q34 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 5 q29 23 rfl rfl) (Classical.byContradiction q78) q21 q44
                                                         have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q34 _ q42 q23 _ (Tropic.spot_intro q8 q34 8 q23 23 rfl rfl) _ _ q47 q69 q25 q44) _ q79
                                                         have q81 := Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q70 _ q80)
                                                         have q83 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q30 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                         have q84 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q30 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                         have q85 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q34 11 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q34 12 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q30)
                                                           (Tropic.Step.cmp_z _ _ _ _ q84) q44
                                                         have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q34 _ q30 _ (@Tropic.spot_intro q8 q34 12 _ 23 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q30
                                                           (Tropic.Mag.leftMark _ _ _ _ q38))) _ q85
                                                         have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q34 _ _ (@Tropic.Mag.ofOne q8 q34 _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl))) _ q86
                                                         have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 11 q30 23 rfl rfl) q83 q17 _ q87
                                                           (@Tropic.checked q8 q34 _ 23 rfl rfl)
                                                         have q89 := @Iff.mp _ (¬Tropic.Cmp q8 q30 q31 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                         have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q34 _ _ (@Tropic.Mag.ofOne q8 q34 _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl))) _ (@Tropic.Mag.plus q8 q34 _ _
                                                           (@Tropic.Mag.marked q8 q34 _ q31 _ (@Tropic.spot_intro q8 q34 14 _ 23 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q31 q38)) _ (@Tropic.Mag.weak q8 q34 _ q42 q31 _
                                                           (Tropic.spot_intro q8 q34 13 q31 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q34 14 _ 23 rfl rfl) (@Tropic.Step.cost_lb q8 q31) (@Tropic.Step.cmp_z q8 q30 q31 q12 q89) q44))
                                                         have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 13 q31 23 rfl rfl) q89 q17 _ q90
                                                           (@Tropic.checked q8 q34 _ 23 rfl rfl)
                                                         have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 15 q14 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                           (@Params.gaps_d q2))) q17 _ (@Tropic.Mag.weak q8 q34 _ q16 q14 _ (Tropic.spot_intro q8 q34 15 q14 23 rfl rfl) q12 _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) (@And.right _ _
                                                           (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rightMark q8 _ _ q16 (Tropic.Mag.leftMark _ _ _ _ q37))) (@Tropic.checked q8 q34 _ 23 rfl rfl)
                                                         have q94 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                         have q95 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q32 q12) (@Iff.refl _) (And.left (And.right q94))
                                                         have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q34 _ _ (@Tropic.Mag.ofOne q8 q34 _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl))) _ (@Tropic.Mag.plus q8 q34 _ _
                                                           (@Tropic.Mag.marked q8 q34 _ q32 _ (@Tropic.spot_intro q8 q34 17 _ 23 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q32 q37)) _ (@Tropic.Mag.weak q8 q34 _ q42 q32 _
                                                           (Tropic.spot_intro q8 q34 16 q32 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q34 17 _ 23 rfl rfl) (@Tropic.Step.cost_lb q8 q32) (@Tropic.Step.cmp_z q8 q16 q32 q12 q95) q44))
                                                         have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 16 q32 23 rfl rfl) q95 q17 _ q96
                                                           (@Tropic.checked q8 q34 _ 23 rfl rfl)
                                                         have q99 := @Iff.mp _ (¬Tropic.Cmp q8 q32 q9 q12) (@Iff.refl _) (@And.right _ _ (And.right q94))
                                                         have q100 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q34 18 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q34 19 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q9)
                                                           (Tropic.Step.cmp_z _ _ _ _ q99) q44
                                                         have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q34 _ q9 _ (@Tropic.spot_intro q8 q34 19 _ 23 rfl rfl) (@Tropic.Mag.leftMark q8 _ q9 q29 q39)) _ q100
                                                         have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q34 _ _ (@Tropic.Mag.ofOne q8 q34 _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl))) _ q101
                                                         have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 18 q9 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                           (And.right q94))) q17 _ q102 (@Tropic.checked q8 q34 _ 23 rfl rfl)
                                                         have q105 := fun (q6 : ¬Tropic.Cmp q8 q9 q11 q12) => have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q12 23 rfl rfl) _ _
                                                           (@Tropic.spot_intro q8 _ 7 q11 23 rfl rfl) q6 q17 _ q81 (@Tropic.checked q8 q34 _ 23 rfl rfl) :); have q92 := (Tropic.Mag.joinOut _ _ _ _
                                                           (Tropic.Mag.joinOut _ _ _ _ q82 q88) q91 :); have q98 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q93) q97 :);
                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q103) :)
                                                         have q106 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 (Slot.mu (s i))) (Classical.byContradiction q105)
                                                         have q107 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q12 q27) (@Iff.refl _) q106
                                                         have q111 := fun (q109 : ¬Tropic.Good q8 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q19 q10) (Slot.t_pos (s i))
                                                           (Tropic.Step.sign_cover _ _ q109)
                                                         have q114 := fun (q112 : ¬Tropic.Good q8 true false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q8 true true q23) (Tropic.Op.ltNot q8 q19 q23) (HB.ell_pos (Slot.I (s i)))
                                                           (Tropic.Step.sign_cover _ _ q112)
                                                         have q115 := Tropic.Step.prod_sign q8 q10 q23 q11 rfl false false (Classical.byContradiction q111) (Classical.byContradiction q114)
                                                         have q116 := Tropic.Lin.ofGood _ _ _ q26 false _ _ (Tropic.spot_intro q8 q34 7 q11 23 rfl rfl) q115
                                                         have q139 := Tropic.Lin.ofZero _ _ false q28 _ (@Tropic.Lin.rzNeg q8 q34 _ (@Tropic.Lin.radd q8 q34 q28 _ (Tropic.spot_intro q8 q34 2 q28 23 rfl rfl) q26 _
                                                           (Tropic.spot_intro q8 q34 3 q26 23 rfl rfl) q19 _ (@Tropic.spot_intro q8 q34 25 q19 23 rfl rfl) (@Tropic.Op.subRow q8 q19 q26)))
                                                         have q140 := Tropic.Lin.ofGood _ _ false q28 true _ _ (Tropic.spot_intro q8 q34 25 q19 23 rfl rfl) rfl
                                                         have q148 := Tropic.checked q8 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
                                                         have q150 := fun (q1 : ¬0 ≤ q5) => have q121 := (fun (q120 : Tropic.Good q8 true false q26) => q1 (@Iff.mpr _ _ (@RTrop.le q4 _ q5) q120) :); have q123 := (fun
                                                           (q108 : ¬Tropic.Promo q8 true q26 q27) => have q117 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q34 0 q27 23 rfl rfl) q108 :); have q118 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.spot (Nat.pow 23 7)) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q34 _ q26 _
                                                           (@Tropic.Lin.radd q8 q34 q27 _ (@Tropic.spot_intro q8 q34 0 q27 23 rfl rfl) q26 _ (Tropic.spot_intro q8 q34 3 q26 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q34 7 q11 23 rfl rfl)
                                                           (@Tropic.Op.subRow q8 q11 q26))) _ q118 :); (Tropic.Lin.finish q8 q34 true q26 false (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q8 q34 3 q26 23 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q119 0 (@Tropic.checked q8 q34 _ 23 rfl rfl) q121 :) :);
                                                           have q124 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123) :); have q127 := (fun (q125 : Tropic.Good q8 false false q26) => have q126 := (@Iff.mpr _
                                                           (Tropic.Good q8 true false q26) (@RTrop.le q4 0 q5) (Tropic.Step.of_zero q8 q26 false q125) :); (q1 q126 :) :); have q132 := (fun (q129 : @Eq (NSA.Obj.El (fixed ℝ))
                                                           (@Scale.R.val q4 0) q26) => have q130 := (Tropic.Step.of_zero q8 q26 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q26) q129) :); have q131 := (@Iff.mpr _ (Tropic.Good q8 true false q26)
                                                           (@RTrop.le q4 0 q5) q130 :); (q1 q131 :) :); have q133 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 0 q5) (Iff.mpr (@Iff.refl _) q132) :); have q135 := (fun
                                                           (q128 : ¬Tropic.Cmp q8 q9 q12 q28) => @Iff.mp _ (¬¬Grow q9 1 q28) (@Iff.refl _) q133 (@Iff.mpr _ _ (@Iff.refl _) q128) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 2 q28 23 rfl rfl) (Classical.byContradiction q135) q17 (Tropic.Mag.rootMark q8 q9) :);
                                                           have q137 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q34 3 q26 23 rfl rfl) _ _ (Tropic.spot_intro q8 q34 0 q27 23 rfl rfl) q124 q127 (Tropic.Mag.twoMark q8 q9) :);
                                                           have q143 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q135) q17 :); have q145 := (fun (q138 : ¬Tropic.Cmp q8 q42 q28 q26) =>
                                                           have q141 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q34 3 q26 23 rfl rfl) q138 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 25))) q140 (Tropic.Pack.spot (Nat.pow 23 3)) q141 :); (Tropic.Lin.finish q8 q34 false q28 true (Tropic.Pack.spot (Nat.pow 23 2))
                                                           (Tropic.spot_intro q8 q34 2 q28 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
                                                           (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.spot (Nat.pow 23 3))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q139 _ q142) 0 (@Tropic.checked q8 q34 _ 23 rfl rfl) q143 :) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q34 2 q28 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q8 q34 3 q26 23 rfl rfl) (Classical.byContradiction q145) q143 (Tropic.Mag.twoMark q8 q9) :); have q147 := (Tropic.Mag.plus _ _ _ _ q136 _
                                                           (Tropic.Mag.plus _ _ _ _ q137 _ q146) :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q34 0 q27 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q8 q34 1 q12 23 rfl rfl) q107 (Tropic.Step.cmp_link _ q42 _ _ q124 q127) _ q147 q148 :); (Tropic.Mag.finish _ _ q149 :)
                                                         exact Classical.byContradiction q150))
  rcases le_or_gt (z.G.res x) 0 with w|w
  · have e := w.antisymm (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toSettings
                              let q3 := q2.G
                              let q4 := Scale.res q3 x
                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                              let q8 := Scale.v q3
                              let q9 := Tropic.Step.one q7
                              let q10 := q2.bar
                              have q11 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q10 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                              let q12 := Scale.v q2.r
                              have q13 := Tropic.Step.cmp_link q7 q12 q10 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                              have q14 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v (Params.d z.toParams)) q12) (Scale.v q2.h)) q8)
                              have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                              let q16 := Scale.R.val q4
                              let q17 := x - q16
                              let q18 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q16
                              let q19 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q17) fun h => q9) (Tropic.fork q7 2 (fun h => q18) (Tropic.fork q7 3 (fun h => q16) fun h =>
                                                                 q10))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Scale.v q2.h) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) fun h => q8)) (Tropic.fork q7 8 (fun h =>
                                Tropic.Step.cost q7 q8) (Tropic.fork q7 9 (fun h => x) fun h => Tropic.Step.zero q7))) }
                              have q20 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q10 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl) (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                (Tropic.Mag.rightMark _ _ _ _ q15)
                              have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q9 9 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q13 _ q20
                                (@Tropic.checked q7 q19 _ 9 rfl rfl)
                              have q22 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                              have q23 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Scale.v q2.h) q9) (@Iff.refl _) (And.left (And.right q22))
                              have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl))) _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.marked q7 q19 _ _ _
                                (@Tropic.spot_intro q7 q19 6 _ 9 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14))) _ (@Tropic.Mag.weak q7 q19 _ _ _ _ (@Tropic.spot_intro q7 q19 5 _ 9 rfl rfl) _ _
                                (@Tropic.spot_intro q7 q19 6 _ 9 rfl rfl) (@Tropic.Step.cost_lb q7 _) (@Tropic.Step.cmp_z q7 q12 _ q9 q23) (@Tropic.Mag.twoMark q7 _)))
                              have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 5 _ 9 rfl rfl) q23 q13 _ q24 (@Tropic.checked q7 q19 _ 9 rfl rfl)
                              let q26 := Tropic.Step.two q7
                              have q27 := Tropic.spot_intro q7 q19 8 (Tropic.Step.cost q7 q8) 9 rfl rfl
                              have q28 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q8 q9) (@Iff.refl _) (@And.right _ _ (And.right q22))
                              have q29 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v (Params.d z.toParams)) q12) (Scale.v q2.h)) q8)
                              have q30 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q7 q19 7 q8 9 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q28) q29
                              have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ q8 _ (@Tropic.spot_intro q7 q19 8 _ 9 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q8 q14)) _ q30
                              have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl))) _ q31
                              have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 7 q8 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q22))) q13 _ q32
                                (@Tropic.checked q7 q19 _ 9 rfl rfl)
                              have q34 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q25) q33
                              have q36 := fun (q5 : ¬Tropic.Cmp q7 q8 x q9) => have q35 := (Tropic.Mag.joinOut _ _ _ _ q34 (@Tropic.Mag.forceOut q7 q19 _ q8 q9 _ (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl) x _
                                (@Tropic.spot_intro q7 q19 9 x 9 rfl rfl) q5 q13 _ (@Tropic.Mag.weak q7 q19 _ _ x _ (@Tropic.spot_intro q7 q19 9 x 9 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl) (@And.right _ _ hx)
                                (@Tropic.Step.cmp_z q7 q8 x q9 q5) (@Tropic.Mag.leftMark q7 _ _ q12 q15)) (@Tropic.checked q7 q19 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q35 :)
                              have q37 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q36)
                              have q38 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q17) (@Iff.refl _) q37
                              have q40 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q7 q19 9 x 9 rfl rfl) (@And.left _ _ hx)
                              have q63 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q18 _ (Tropic.spot_intro q7 q19 2 q18 9 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) _ _
                                (@Tropic.spot_intro q7 q19 10 _ 9 rfl rfl) (@Tropic.Op.subRow q7 _ q16)))
                              have q64 := Tropic.spot_intro q7 q19 10 (Tropic.Step.zero q7) 9 rfl rfl
                              have q72 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                              have q74 := fun (q1 : ¬0 ≤ q4) => have q45 := (fun (q44 : Tropic.Good q7 true false q16) => q1 (@Iff.mpr _ _ (@RTrop.le q3 _ q4) q44) :); have q47 := (fun (q39 : ¬Tropic.Promo q7 true q16 q17) =>
                                have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q17 9 rfl rfl) q39 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 9)) q40 (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 0))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q16 _ (@Tropic.Lin.radd q7 q19 q17 _ (@Tropic.spot_intro q7 q19 0 q17 9 rfl rfl) q16 _
                                (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) x _ (@Tropic.spot_intro q7 q19 9 x 9 rfl rfl) (@Tropic.Op.subRow q7 x q16))) _ q42 :); (Tropic.Lin.finish q7 q19 true q16 false (Tropic.Pack.spot (Nat.pow 9 3))
                                (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q43 0 (@Tropic.checked q7 q19 _ 9 rfl rfl) q45 :) :);
                                have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :); have q51 := (fun (q49 : Tropic.Good q7 false false q16) => have q50 := (@Iff.mpr _ (Tropic.Good q7 true false q16)
                                (@RTrop.le q3 0 q4) (Tropic.Step.of_zero q7 q16 false q49) :); (q1 q50 :) :); have q56 := (fun (q53 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val q3 0) q16) => have q54 := (Tropic.Step.of_zero q7 q16 false
                                (@Iff.mp _ _ (@Tropic.Op.eqZero q7 q16) q53) :); have q55 := (@Iff.mpr _ (Tropic.Good q7 true false q16) (@RTrop.le q3 0 q4) q54 :); (q1 q55 :) :); have q57 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 0 q4)
                                (Iff.mpr (@Iff.refl _) q56) :); have q59 := (fun (q52 : ¬Tropic.Cmp q7 q8 q9 q18) => @Iff.mp _ (¬¬Grow q8 1 q18) (@Iff.refl _) q57 (@Iff.mpr _ _ (@Iff.refl _) q52) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q18 9 rfl rfl) (Classical.byContradiction q59) q13 (Tropic.Mag.rootMark q7 q8) :); have q61 := (Tropic.Mag.weak _ _ _ q26 _ _
                                (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q17 9 rfl rfl) q48 q51 (Tropic.Mag.twoMark q7 q8) :); have q67 := (Tropic.Step.cmp_link _ _ _ _
                                (Classical.byContradiction q59) q13 :); have q69 := (fun (q62 : ¬Tropic.Cmp q7 q26 q18 q16) => have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) q62 :);
                                have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))) (Tropic.Lin.ofGood _ _ false q18 true _ _ q64 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q65 :);
                                (Tropic.Lin.finish q7 q19 false q18 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q7 q19 2 q18 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))) (Tropic.Pack.spot
                                (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q66) 0 (@Tropic.checked q7 q19 _ 9 rfl rfl) q67 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q18 9 rfl rfl) _ _
                                (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) (Classical.byContradiction q69) q67 (Tropic.Mag.twoMark q7 q8) :); have q71 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q61 _ q70) :);
                                have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q17 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q9 9 rfl rfl) q38 (Tropic.Step.cmp_link _ q26 _ _ q48 q51) _ q71 q72 :);
                                (Tropic.Mag.finish _ _ q73 :)
                              exact Classical.byContradiction q74))
    rw [min_eq_left (w.trans n), ← dim hx]
    apply le_antisymm (Hom.rank_le_left _)
    rw [dim hx,e,mul_zero]
    exact Sub.dim_nonneg _
  rcases le_total (Scale.sum (fun i => z.G.res (s i).mu)) (z.G.res x) with k|k
  · obtain ⟨c,nc,vc,e⟩ : ∃ c : z.G.R, 0 ≤ c ∧ c ≤ 1 ∧
        c * z.G.res x = Scale.sum (fun i => z.G.res (s i).mu) :=
      ⟨_,div_nonneg n w.le,(div_le_one w).mpr k,div_mul_cancel₀ _ w.ne'⟩
    let y := c.val*x
    have hy : z.Width y := by unfold y; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toParams
                                         let q3 := q2.toSettings
                                         let q4 := q3.G
                                         let q5 := Scale.R.val c * x
                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                         let q9 := Scale.v (Params.d q2)
                                         let q10 := Tropic.Step.one q8
                                         have q11 := Tropic.Step.prod_sign q8 (Scale.R.val c) x q5 rfl false false (@Iff.mp _ _ (@RTrop.le q4 _ c) nc) (@And.left _ _ hx)
                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q4) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                         have q15 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) (Scale.v q4) q10 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                         have q16 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => Scale.R.val c) (Tropic.fork q8 3 (fun h => x)
                                           fun h => Tropic.Op.sub q8 (Scale.R.val c) q10)) }) 0 q10 11 rfl rfl
                                         have q17 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q16)
                                         have q18 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => Scale.R.val c) (Tropic.fork q8 3 (fun h => x)
                                           fun h => Tropic.Op.sub q8 (Scale.R.val c) q10)) }) 2 (Scale.R.val c) 11 rfl rfl
                                         have q19 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => Scale.R.val c) (Tropic.fork q8 3 (fun h => x)
                                           fun h => Tropic.Op.sub q8 (Scale.R.val c) q10)) }) 3 x 11 rfl rfl
                                         have q20 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => Scale.R.val c) (Tropic.fork q8 3 (fun h => x)
                                           fun h => Tropic.Op.sub q8 (Scale.R.val c) q10)) }) 1 q5 11 rfl rfl
                                         have q22 := Tropic.Mag.ofUnit q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => Scale.R.val c) (Tropic.fork q8 3 (fun h => x)
                                           fun h => Tropic.Op.sub q8 (Scale.R.val c) q10)) }) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q17
                                         have q29 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => Scale.R.val c) (Tropic.fork q8 3 (fun h => x)
                                           fun h => Tropic.Op.sub q8 (Scale.R.val c) q10)) }) 4 (Tropic.Op.sub q8 (Scale.R.val c) q10) 11 rfl rfl
                                         have q30 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val c) (@Scale.R.val q4 1)) (Tropic.Good q8 true true (Tropic.Op.sub q8 (Scale.R.val c) q10)) (Tropic.Op.leSub q8 (Scale.R.val c) q10)
                                           (Iff.mp (@RTrop.le q4 c 1) vc)
                                         have q31 := Tropic.Lin.ofGood _ _ _ (Scale.R.val c) _ _ _ q29 q30
                                         let q39 := Scale.R.val (Scale.res q4 x)
                                         have q41 := fun (q38 : Tropic.Good q8 false false q39) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q39) (¬Tropic.Good q8 true true q39) (Tropic.Op.ltNot q8
                                           (Tropic.Step.zero q8) q39) (@Iff.mp _ _ (@RTrop.lt q4 _ _) w) (Tropic.Step.of_zero q8 q39 true q38)
                                         have q44 := fun (q42 : ¬Tropic.Good q8 true false q39) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q39) (¬Tropic.Good q8 true true q39) (Tropic.Op.ltNot q8
                                           (Tropic.Step.zero q8) q39) (@Iff.mp _ _ (@RTrop.lt q4 _ _) w) (Tropic.Step.sign_cover _ _ q42)
                                         let q45 := Scale.R.val c * q39
                                         have q46 := Tropic.Step.prod_sign q8 (Scale.R.val c) q39 q45 rfl false false (@Iff.mp _ _ (@RTrop.le q4 _ c) nc) (Classical.byContradiction q44)
                                         have q55 := fun (q1 : ¬Params.Width q2 q5) => have q13 := (fun (q6 : Tropic.Cmp q8 q9 q5 q10) => have q12 := (@And.intro (0 ≤ q5) (Scale.Mod (Params.d q2) q5) q11 q6 :); (q1 q12 :) :);
                                           have q21 := (Tropic.Mag.ofMul _ _ _ _ q18 _ _ q19 _ _ q20 (@Eq.refl (Hy ℝ) q5) (Tropic.Step.cmp_z _ _ _ _ q13) :); have q23 := (Tropic.Mag.ofUnit q8
                                           ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => Scale.R.val c) (Tropic.fork q8 3 (fun h => x) fun h => Tropic.Op.sub q8
                                           (Scale.R.val c) q10)) }) q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) q21 :);
                                           have q26 := (fun (q24 : Tropic.Good q8 false false x) => have q25 := (Tropic.Step.prod_right q8 (Scale.R.val c) x q5 rfl q24 :); (Tropic.Step.cmp_z _ _ _ _ q13 q25 :) :);
                                           have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q16 (@And.right _ _ hx) q26 (Tropic.Mag.rootMark q8 q9) :); have q37 := (fun (q35 : Tropic.Good q8 false false (Scale.R.val c)) =>
                                           have q36 := (Tropic.Step.prod_left q8 (Scale.R.val c) x q5 rfl q35 :); (Tropic.Step.cmp_z _ _ _ _ q13 q36 :) :); have q49 := (fun (q34 : Tropic.Good q8 true true (Scale.R.val c)) =>
                                           have q47 := (Tropic.Step.prod_sign q8 (Scale.R.val c) q39 q45 rfl true false q34 (Classical.byContradiction q44) :); (Tropic.Step.prod_nz q8 (Scale.R.val c) q39 q45 rfl q37 q41
                                           (Tropic.Step.sign_zero _ _ q46 q47) :) :); have q51 := (fun (q28 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) (Scale.R.val c) q10) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
                                           (@Tropic.Lin.ofZero q8 _ _ _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 4 _ 11 rfl rfl) q10 _ q16 _ _ q18 (@Tropic.Op.subRow q8 _ q10))) _ q32 :); (Tropic.Lin.finish q8
                                           ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q5) (Tropic.fork q8 2 (fun h => Scale.R.val c) (Tropic.fork q8 3 (fun h => x) fun h => Tropic.Op.sub q8
                                           (Scale.R.val c) q10)) }) true (Scale.R.val c) true (Tropic.Pack.spot (Nat.pow 11 2)) q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                           (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 11 4))))) q33 0 (@Tropic.checked q8 _ _ 11 rfl rfl) q49 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q16 (Classical.byContradiction q51) q37 (Tropic.Mag.twoMark q8 q9) :);
                                           have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) _ (Tropic.Mag.plus _ _ _ _ q27 _ q52) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q5 11 rfl rfl) q13 q15 _ q53 (@Tropic.checked q8 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :)
                                         exact Classical.byContradiction q55)
    have l : y ≤ x := mul_le_of_le_one_left hx.1 vc
    have j := balanced hy leg live apart (by
      unfold y; rw [Scale.res_mul c.mod (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toSettings
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             let q5 := q2.bar
                                             let q6 := Tropic.Step.one q4
                                             have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             let q8 := Scale.v q2.r
                                             have q9 := Tropic.Step.cmp_link q4 q8 q5 q6 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                             have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (Params.d z.toParams)) q8) (Scale.v q2.h)) (Scale.v q2.G))
                                             have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                             have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                               (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 1 q5 7 rfl rfl
                                             have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                               (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 0 q6 7 rfl rfl
                                             have q14 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rightMark _ _ _ _ q11)
                                             have q15 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                               (@Params.gaps_d _))) q9 _ q14 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                             have q16 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q17 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Scale.v q2.h) q6) (@Iff.refl _) (And.left (And.right q16))
                                             have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q13)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _
                                               (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _
                                               (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 q8 _ q6 q17) (@Tropic.Mag.twoMark q4 _)))
                                             have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q17 q9 _ q18 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                             have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                               (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 4 (Scale.v q2.G) 7 rfl rfl
                                             have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                               (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 5 (Tropic.Step.cost q4
                                               (Scale.v q2.G)) 7 rfl rfl
                                             have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.h) (Scale.v q2.G) q6) (@Iff.refl _) (@And.right _ _ (And.right q16))
                                             have q23 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (Params.d z.toParams)) q8) (Scale.v q2.h)) (Scale.v q2.G))
                                             have q24 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q20 _ _ q21 (Tropic.Step.cost_lb q4 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q22) q23
                                             have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q10)) _ q24
                                             have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q13)) _ q25
                                             have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q16))) q9 _ q26
                                               (@Tropic.checked q4 _ _ 7 rfl rfl)
                                             have q28 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q19) q27
                                             have q30 := fun (q1 : ¬Scale.Mod q2.G x) => have q29 := (Tropic.Mag.joinOut _ _ _ _ q28 (@Tropic.Mag.forceOut q4 _ _ _ q6 _ q13 x _ (@Tropic.spot_intro q4 _ 6 x 7 rfl rfl) q1 q9 _
                                               (@Tropic.Mag.weak q4 _ _ _ x _ (@Tropic.spot_intro q4 _ 6 x 7 rfl rfl) q6 _ q13 (@And.right _ _ hx) (@Tropic.Step.cmp_z q4 _ x q6 q1) (@Tropic.Mag.leftMark q4 _ _ q8 q11))
                                               (@Tropic.checked q4 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q29 :)
                                             exact Classical.byContradiction q30)),Scale.res_val,e])
    rw [min_eq_right k,← volume leg live]
    refine le_antisymm (Hom.rank_le_right _) ((Hom.surjective_iff_dim_le_rank).mp ?_)
    have r : (Hom.pi (fun i => z.ev (s i) x)).comp (z.vx y x 1) = Hom.pi (fun i => z.ev (s i) y) := by
      ext a i
      rw [Hom.comp_apply,Hom.eval_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (leg J) ‹Plot x›))
        (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_ev z J) (Plot.app (leg J) ‹Plot x_1›)) (legal_auto x J)),Hom.eval_pi
        (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (leg J) ‹Plot x›))
        (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_ev z J) (Plot.app (leg J) ‹Plot x›)) (legal_auto y J)),← Hom.comp_apply,inc (live i) hy hx l]
    rw [← r] at j
    intro _ a
    obtain ⟨b,rfl⟩ := j a
    exact ⟨_,(Hom.comp_apply ..).symm⟩
  have u := w.trans_le k
  obtain ⟨c,nc,vc,e⟩ : ∃ c : z.G.R, 0 < c ∧ c ≤ 1 ∧
      c * Scale.sum (fun i => z.G.res (s i).mu) = z.G.res x :=
    ⟨_,div_pos w u,(div_le_one u).mpr k,div_mul_cancel₀ _ u.ne'⟩
  let t (i) := Slot.mk (s i).I (c.val*(s i).t) (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := Slot.t (s i)
                                                    let q3 := Scale.R.val c * q2
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Tropic.Step.zero q5
                                                    have q10 := fun (q8 : Tropic.Good q5 false false (Scale.R.val c)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) (Scale.R.val c)) (¬Tropic.Good q5 true true
                                                      (Scale.R.val c)) (Tropic.Op.ltNot q5 q6 (Scale.R.val c)) (Iff.mp (@RTrop.lt _ _ c) nc) (Tropic.Step.of_zero q5 (Scale.R.val c) true q8)
                                                    have q13 := fun (q11 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q6 q2) (Slot.t_pos (s i)) (Tropic.Step.of_zero q5 q2 true q11)
                                                    have q16 := fun (q14 : ¬Tropic.Good q5 true false (Scale.R.val c)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) (Scale.R.val c)) (¬Tropic.Good q5 true true
                                                      (Scale.R.val c)) (Tropic.Op.ltNot q5 q6 (Scale.R.val c)) (Iff.mp (@RTrop.lt _ _ c) nc) (Tropic.Step.sign_cover _ _ q14)
                                                    have q19 := fun (q17 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q6 q2) (Slot.t_pos (s i)) (Tropic.Step.sign_cover _ _ q17)
                                                    have q20 := Tropic.Step.prod_sign q5 (Scale.R.val c) q2 q3 rfl false false (Classical.byContradiction q16) (Classical.byContradiction q19)
                                                    have q22 := fun (q7 : Tropic.Good q5 true true q3) => Tropic.Step.prod_nz q5 (Scale.R.val c) q2 q3 rfl q10 q13 (Tropic.Step.sign_zero _ _ q20 q7)
                                                    have q23 := @Iff.mpr (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q6 q3) q22
                                                    exact Classical.byContradiction (fun (q1 : ¬0 < q3) => q1 q23))) (s i).b_le
  have l (i) : t i ≤ s i := by
    simp [t,Slot.le_def,HB.subset]
    exact mul_le_of_le_one_left (by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Slot.t (s i))
                                     have q7 := fun (q2 : ¬Tropic.Good q4 true false (Slot.t (s i))) => @Iff.mp (0 < Slot.t (s i)) (¬Tropic.Good q4 true true (Slot.t (s i))) q5 (Slot.t_pos (s i)) (Tropic.Step.sign_cover _ _ q2)
                                     have q8 := fun (q1 : ¬0 ≤ Slot.t (s i)) => q1 (Classical.byContradiction q7)
                                     exact Classical.byContradiction q8)) vc
  have lt : Legal t := by unfold t; exact fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) =>
                            Transfer.Prog.plot_read { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 } // ρ.1.1.2.b ≤ ↑2 * ρ.1.1.2.a } (fun
                            (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 } // ρ.1.1.2.b ≤ ↑2 * ρ.1.1.2.a }) => Stamp) (fun (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 } // ρ.1.1.2.b ≤ ↑2 * ρ.1.1.2.a }) =>
                            { toBand := ρ.1.1.1.2, t := ρ.1.1.2, t_pos := Slot.mk._proof_1 ρ, b_le := Slot.mk._proof_2 ρ }) (Transfer.Prog.plot_assumeProof { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 } (fun
    (ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // 0 < ρ.2 }) => ρ.1.1.2.b ≤ ↑2 * ρ.1.1.2.a) (Transfer.Prog.plot_assumeProof ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ) => 0 < ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Band) (fun (ρ : (_ : PUnit.{1}) × Band) => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun
    (ρ : (_ : PUnit.{1}) × Stamp) => Band) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›))))
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun
    (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty ↑c) J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun (ρ : (_ : PUnit.{1}) × Stamp) => ℝ) (fun
    (ρ : (_ : PUnit.{1}) × Stamp) => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›))))))))
  have h (i) := (live i).mono (l i)
  have v : z.G.res x = Scale.sum (fun i => z.G.res (t i).mu) := by
    rw [← e,← Scale.sum_mul _ (lm leg live)]
    apply congrArg Scale.sum; funext i
    rw [show (t i).mu = c.val*(s i).mu by simp [t,Slot.mu,Slot.ell,mul_assoc],
      Scale.res_mul c.mod (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := z.toParams
                               let q3 := q2.toSettings
                               let q4 := q3.G
                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                               let q7 := Scale.v q3.u
                               let q8 := q3.bar
                               let q9 := Tropic.Step.one q6
                               have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                               let q11 := Scale.v q3.r
                               have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                               let q14 := Slot.t (s i)
                               let q15 := Tropic.Step.zero q6
                               have q17 := fun (q13 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos (s i)) (Tropic.Step.of_zero q6 q14 true q13)
                               let q19 := HB.ell (Slot.I (s i))
                               have q21 := fun (q18 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (s i))) (Tropic.Step.of_zero q6 q19 true q18)
                               have q22 := Tropic.Step.prod_nz q6 q14 q19 (q14 * Slot.ell (s i)) rfl q17 q21
                               let q23 := Params.slotCap q2
                               let q24 := Params.floorWide q2
                               let q25 := Scale.v (Params.d q2)
                               let q26 := Scale.v q3.h
                               let q27 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q14 * Slot.ell (s i)) (Tropic.fork q6 2 (fun h => q14) fun h =>
                                                                  q19)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q23) fun h => q23) (Tropic.fork q6 6 (fun h => q24) fun h => Tropic.Step.cost q6 q24)))
                                                                  (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q25) fun h => Tropic.Step.cost q6 q25) (Tropic.fork q6 10 (fun h => q8) fun h => q26)) (Tropic.fork q6 13
                                 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q26) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 (Scale.v q4)) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q14 q23) fun h =>
                                 Tropic.Op.sub q6 q9 q19)))) }
                               have q28 := Tropic.spot_intro q6 q27 1 (q14 * Slot.ell (s i)) 13 rfl rfl
                               have q29 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (q14 * Slot.ell (s i))
                               have q30 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) _ _ q28 q29 q22
                               have q31 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26) _ q30
                               have q32 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26)
                               have q33 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
                               have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                               have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q34)
                               have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                               let q37 := Tropic.Step.two q6
                               have q38 := Tropic.spot_intro q6 q27 4 (Tropic.Step.cost q6 q23) 13 rfl rfl
                               have q39 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26)
                               have q40 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q36) q39
                               have q43 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q14 q23)) (Tropic.Op.leSub q6 q14 q23) (And.right (And.right (live i)))
                               have q44 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q27 15 _ 13 rfl rfl) q43
                               have q48 := fun (q41 : ¬Tropic.Promo q6 true q14 q23) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q27 _ q14 _
                                 (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 15 _ 13 rfl rfl) q23 _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl)
                                 (@Tropic.Op.subRow q6 q14 q23))) _ q45 :); (Tropic.Lin.finish q6 q27 true q14 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q46 0 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                                               (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos (s i))) :)
                               have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                               have q50 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q49 q17 q39
                               have q52 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) q19 _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) q9 _
                                 (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q19)))
                               have q56 := fun (q54 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q9) (Slot.ell_lt (s i)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 q19)
                                 (@Tropic.Step.sign_cover q6 _ q54))
                               have q57 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) (Classical.byContradiction q56)
                               have q60 := fun (q51 : ¬Tropic.Cmp q6 q37 q19 q9) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) q51 :); have q58 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q53 (Tropic.Pack.spot (Nat.pow 13 16)) q57 :);
                                 (Tropic.Lin.finish q6 q27 true q19 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot
                                    (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (s i)))) :)
                               have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (Classical.byContradiction q60) q21 q39
                               have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
                               have q63 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q35) _ q62
                               have q64 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                               have q66 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q24 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                               have q67 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                               have q68 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 6 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q67) q39
                               have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q27 _ q24 _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q24 (Tropic.Mag.leftMark _ _ _ _ q33))) _ q68
                               have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl))) _ q69
                               have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 6 q24 13 rfl rfl) q66 q12 _ q70 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                               have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q25 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                               have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl))) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.marked q6 q27 _ q25 _
                                 (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q25 q33)) _ (@Tropic.Mag.weak q6 q27 _ q37 q25 _ (Tropic.spot_intro q6 q27 8 q25 13 rfl rfl) _ _
                                 (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q25) (@Tropic.Step.cmp_z q6 q24 q25 q9 q72) q39))
                               have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q25 13 rfl rfl) q72 q12 _ q73 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                               have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q12 _
                                 (@Tropic.Mag.weak q6 q27 _ q11 q8 _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                 (@Tropic.Mag.rightMark q6 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q32))) (@Tropic.checked q6 q27 _ 13 rfl rfl)
                               have q77 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                               have q78 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q26 q9) (@Iff.refl _) (And.left (And.right q77))
                               have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl))) _ (@Tropic.Mag.plus q6 q27 _ _ (@Tropic.Mag.marked q6 q27 _ q26 _
                                 (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q26 q32)) _ (@Tropic.Mag.weak q6 q27 _ q37 q26 _ (Tropic.spot_intro q6 q27 11 q26 13 rfl rfl) _ _
                                 (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q26) (@Tropic.Step.cmp_z q6 q11 q26 q9 q78) q39))
                               have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 11 q26 13 rfl rfl) q78 q12 _ q79 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                               have q82 := Tropic.Mag.weak _ _ _ q37 _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q26 _ q9 (@Iff.mp _ _
                                 (@Iff.refl _) (@And.right _ _ (And.right q77)))) q39
                               have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q27 _ _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q23 q34)) _ q82
                               have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl))) _ q83
                               have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q77))) q12 _ q84
                                 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                               have q87 := fun (q1 : ¬Scale.Mod q4 (Slot.mu (s i))) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ q28 q1 q12 _ q63 q64 :);
                                 have q75 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q71) q74 :); have q81 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q76) q80 :);
                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q85) :)
                               exact Classical.byContradiction q87)),Scale.res_val]
  have j := (balanced hx lt h (by simpa [Slot.Apart,t] using apart) v).bijective
    (by rw [dim hx,volume lt h,v])
  rw [min_eq_left k,← dim hx]
  refine le_antisymm (Hom.rank_le_left _) (Hom.injective_iff_dim_le_rank.mp ?_)
  have r : (Hom.block (fun i => z.res (s i) (t i))).comp (Hom.pi (fun i => z.ev (s i) x)) =
      Hom.pi (fun i => z.ev (t i) x) := by
    ext a i
    rw [Hom.comp_apply,Hom.eval_block (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (leg J) ‹Plot x›))
      (hB := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (lt J) ‹Plot x›))
      (hg := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_res z J) (Plot.app (leg J) ‹Plot x›)) (Plot.app (lt J) ‹Plot x›)),Hom.eval_pi
      (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (leg J) ‹Plot x›))
      (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_ev z J) (Plot.app (leg J) ‹Plot x_1›)) (legal_auto x J)),Hom.eval_pi
      (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (lt J) ‹Plot x›))
      (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_ev z J) (Plot.app (lt J) ‹Plot x_1›)) (legal_auto x J)),← Hom.comp_apply,band (live i) (l i) hx]
  rw [← r] at j
  intro _ _ _ f
  exact j.1 (by rw [Hom.comp_apply,Hom.comp_apply,f])

end Plates

end OAI.NumberTheory.RankCircuits.Square
