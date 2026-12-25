-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Sections
public import OAI.NumberTheory.EllipticRank.Rebase.ThroughPre
public import OAI.NumberTheory.EllipticRank.Rebase.Many
public import OAI.NumberTheory.EllipticRank.Rebase.Shrink
public import OAI.NumberTheory.EllipticRank.Rebase.Reed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

section
open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem fan {P : RadialView X} {Q : RadialView X'} {a b}
    (h : P.On a b) (s : ∀ x, Sends r r (P x) (Q x))
    (leg : Legal Q) :
    Q.On a b :=
  ⟨leg, fun x y => ((s x).comp (s y)).eq (s _) (h.comp x y),
    (s a).zero_of h.left,(s b).self h.right⟩

theorem Frames.shade {P : RadialView X} {Q : RadialView X'} {a b}
    (hr : Frames r L U)
    (h : P.On a b) (s : ∀ x, Sends r r (P x) (Q x))
    {x y} (e : x ≤ y) :
    (Q.slice x y).range.dim =
      ((P.slice x y).image U).dim - ((P.slice x y).image L).dim := by
  exact ((s y).sub (s x)).projector_dim hr (h.slice_proj e)

end

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem evap
    {I : NSA.Obj.{0}} [b.paper.G.Small I] {x} {s : I → Slot} (hx : b.paper.Width x)
    (leg : Legal s) (live : ∀ i, b.paper.Live (s i))
    (apart : ∀ i j, i ≠ j → (s i).Apart (s j))
    (d : b.paper.G.res x = Scale.sum (fun i => b.paper.G.res (s i).mu)) :
    (Hom.pi (fun i => b.paper.ev (s i) x)).Surjective := by
  have : z.G.Small I := show b.paper.G.Small I from inferInstance
  have raw : ∀ i, z.Live (s i) := live
  change z.G.res x = Scale.sum (fun i => z.G.res (s i).mu) at d
  have factor (k : z.G.R) :
      k * z.G.res x = Scale.sum (fun i => k * z.G.res (s i).mu) := by
    rw [d, ← Scale.sum_mul]
    exact Scale.legal_res_of_mod (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
      (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
      (leg J) ‹Plot x›))))))) (
                                             fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 _
                                                          let q2 := z.toParams
                                                          let q3 := q2.toSettings
                                                          let q4 := q3.G
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := Tropic.Step.two q6
                                                          let q8 := (paper b).toSettings
                                                          let q9 := Scale.v q8.G
                                                          let q10 := Tropic.Step.one q6
                                                          have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q9 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                          have q12 := Tropic.Step.cmp_link q6 (Scale.v q8.sharp) q9 q10 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                          let q14 := Slot.t (s i)
                                                          let q15 := Tropic.Step.zero q6
                                                          have q17 := fun (q13 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos (s i))
                                                            (Tropic.Step.of_zero q6 q14 true q13)
                                                          let q19 := HB.ell (Slot.I (s i))
                                                          have q21 := fun (q18 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (s i)))
                                                            (Tropic.Step.of_zero q6 q19 true q18)
                                                          let q22 := q14 * Slot.ell (s i)
                                                          let q23 := Params.slotCap q2
                                                          let q24 := Params.floorWide q2
                                                          let q25 := Scale.v (Params.d q2)
                                                          let q26 := Scale.v q3.h
                                                          let q27 := Scale.v q4
                                                          let q28 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q22) (Tropic.fork q6 2 (fun h =>
                                                                                             q14) fun h => q19)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q23) fun h => q23) (Tropic.fork q6 6 (fun h => q24) fun h =>
                                                                                             Tropic.Step.cost q6 q24))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q25) fun h => Tropic.Step.cost q6 q25)
                                                            (Tropic.fork q6 10 (fun h => q3.bar) fun h => q26)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q26) fun h => q27) (Tropic.fork q6 14 (fun h =>
                                                            Tropic.Step.cost q6 q27) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q14 q23) fun h => Tropic.Op.sub q6 q10 q19)))) }
                                                          have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q28 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 3 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 1 q22 13 rfl rfl)
                                                            (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) (Tropic.Step.prod_nz q6 q14 q19 q22 rfl q17 q21)
                                                          let q30 := Scale.v q3.r
                                                          let q31 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q27 q23) q24) q25) q30) q26
                                                          have q32 := Tropic.Mag.leftMark q6 q31 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q27 q23) q24) q25) q30) q26 (Tropic.Mag.rootMark q6 q31)
                                                          have q33 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
                                                          have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                          have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 4 _ 13 rfl rfl) q34
                                                          have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q29) _ q35
                                                          let q37 := Scale.v q3.u
                                                          have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q23 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                          have q39 := Tropic.spot_intro q6 q28 4 (Tropic.Step.cost q6 q23) 13 rfl rfl
                                                          have q40 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q28 5 q23 13 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q6 q31)
                                                          have q43 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q14 q23)) (Tropic.Op.leSub q6 q14 q23) (And.right (And.right (raw i)))
                                                          have q44 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q28 15 _ 13 rfl rfl) q43
                                                          have q48 := fun (q41 : ¬Tropic.Promo q6 true q14 q23) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q28 5 q23 13 rfl rfl) q41 :);
                                                            have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q44 :);
                                                            have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q28 _ q14 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 15 _ 13 rfl rfl) q23 _
                                                            (Tropic.spot_intro q6 q28 5 q23 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q28 2 q14 13 rfl rfl) (@Tropic.Op.subRow q6 q14 q23))) _ q45 :);
                                                            (Tropic.Lin.finish q6 q28 true q14 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q28 2 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q46 0 (@Tropic.checked q6 q28 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos
                                                            (s i))) :)
                                                          have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                                          have q50 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q28 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 5 q23 13 rfl rfl) q49 q17 (Tropic.Mag.twoMark q6 q31)
                                                          have q52 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q6 q28 _ (@Tropic.Lin.radd q6 q28 _ _ (@Tropic.spot_intro q6 q28 16 _ 13 rfl rfl) q19 _
                                                            (Tropic.spot_intro q6 q28 3 q19 13 rfl rfl) q10 _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) (@Tropic.Op.subRow q6 q10 q19)))
                                                          have q56 := fun (q54 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q10 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q10) (Slot.ell_lt (s i)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q6 q10 q19) (@Tropic.Step.sign_cover q6 _ q54))
                                                          have q57 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q28 16 _ 13 rfl rfl) (Classical.byContradiction q56)
                                                          have q60 := fun (q51 : ¬Tropic.Cmp q6 q7 q19 q10) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) q51 :);
                                                            have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q53 (Tropic.Pack.spot (Nat.pow 13 16)) q57 :);
                                                            (Tropic.Lin.finish q6 q28 true q19 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q28 3 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0 (@Tropic.checked q6 q28 _ 13 rfl rfl)
                                                               (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (s i)))) :)
                                                          have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q28 3 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) (Classical.byContradiction q60) q21
                                                            (Tropic.Mag.twoMark q6 q31)
                                                          have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
                                                          have q63 := Tropic.checked q6 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                          have q65 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q24 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                          have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl)
                                                          have q67 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q24 q33)
                                                          have q68 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q24 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                          have q69 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q28 6 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q24)
                                                            (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q6 q31)
                                                          have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q67 _ q69)
                                                          have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 6 q24 13 rfl rfl) q65 q12 _ q70
                                                            (@Tropic.checked q6 q28 _ 13 rfl rfl)
                                                          have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q25 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                          have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q25 (Tropic.Mag.leftMark _ _ _ _ q32))
                                                          have q74 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q25 q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                          have q75 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q28 8 q25 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q25)
                                                            (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q6 q31)
                                                          have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
                                                          have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 8 q25 13 rfl rfl) q72 q12 _ q76
                                                            (@Tropic.checked q6 q28 _ 13 rfl rfl)
                                                          have q79 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                          have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q25 q3.bar q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                          have q81 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q28 10 _ 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) (And.left q79) (Tropic.Step.cmp_z _ _ _ _ q80)
                                                            (@Tropic.Mag.rightMark q6 q31 _ q30 q32)
                                                          have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@Params.gaps_d q2))) q12 _ q81 (@Tropic.checked q6 q28 _ 13 rfl rfl)
                                                          have q83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q26 (Tropic.Mag.rootMark q6 q31))
                                                          have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q30 q26 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q79))
                                                          have q85 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q28 11 q26 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q26)
                                                            (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q6 q31)
                                                          have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q83 _ q85)
                                                          have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 11 q26 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                            (@And.right _ _ q79))) q12 _ q86 (@Tropic.checked q6 q28 _ 13 rfl rfl)
                                                          have q89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                                          have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q28 14 _ 13 rfl rfl) q89
                                                          have q91 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q27 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q79))
                                                          have q92 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q28 13 q27 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q28 14 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q27)
                                                            (Tropic.Step.cmp_z _ _ _ _ q91) (Tropic.Mag.twoMark q6 q31)
                                                          have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q90 _ q92)
                                                          have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q28 13 q27 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@And.right _ _ q79))) q12 _ q93 (@Tropic.checked q6 q28 _ 13 rfl rfl)
                                                          have q96 := fun (q1 : ¬Scale.Mod q4 (Slot.mu (s i))) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q28 0 q10 13 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q28 1 q22 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q36 _ q62) q63 :); have q78 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q64 q71) q77 :); have q88 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q82) q87 :);
                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q94) :)
                                                          exact Classical.byContradiction q96))
  have inj := (b.fx (b.slim hx)).pi_inj (y := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_V z.toSheets J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
    (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))))))) (y' := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X (paper b).toSheets J) (Plot.app (leg J) ‹Plot x›))
    (k := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Sheets.legal_restrict z.toSheets J) (legal_auto b.L J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
    (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))))))) (g := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plates.legal_ev z J) (Plot.app (leg J) ‹Plot x_1›)) (legal_auto x J))
    (g' := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plates.legal_ev (paper b) J) (Plot.app (leg J) ‹Plot x_1›)) (legal_auto x J)) (K := fun i => z.restrict b.L (s i).mu) (f' := fun i => b.paper.ev (s i) x)
    (fun i {_ _} m => (b.fx (b.slim (live i).mu)).lower_iff ((b.sends_ev (live i) hx).sends m))
    (z.ev_pi_inj (b.width hx) leg raw apart d.le)
    (by
      rw [Sub.dim_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_V z.toSheets J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
        ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
        (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))))))) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Sheets.legal_restrict z.toSheets J) (legal_auto b.L J)) (Transfer.Prog.plot_read
        ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J)
        (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))) (Transfer.Prog.plot_read
        ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ =>
        ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))))))) (fun i => z.restrict b.L (s i).mu),b.syncL.dim_restrict (b.width hx), factor]
      exact congrArg Scale.sum <| funext fun i => b.syncL.dim_restrict (raw i).mu)
  refine (inj.bijective ?_).2
  apply le_of_eq
  exact (dim_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X (paper b).toSheets J) (Plot.app (leg J) ‹Plot x›)) _).trans ((congrArg Scale.sum <| funext fun i =>
    b.dim_slim (b.slim (live i).mu)).trans
      ((factor _).symm.trans (b.dim_slim (b.slim hx)).symm))

theorem band {s t x} (hs : b.paper.Live s) (ht : t ≤ s) (hx : b.paper.Width x) :
    (b.paper.res s t).comp (b.paper.ev s x) = b.paper.ev t x :=
  ((b.sends_res hs ht).comp (b.sends_ev hs hx)).eq (b.sends_ev (hs.mono ht) hx)
    (z.res_ev hs ht (b.width hx))

theorem swing {s x y} (hs : b.paper.Live s) (hx : b.paper.Width x)
    (hy : b.paper.Width y) (h : x ≤ y) :
    (b.paper.ev s y).comp (b.paper.vx x y 1) = b.paper.ev s x := by
  have j := hx.pass hy (by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            let q2 := (paper b).toSettings
                            let q3 := Scale.v q2.sharp
                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                            let q7 := Tropic.Step.two q6
                            let q8 := x - y
                            let q9 := max q8 0
                            let q10 := Tropic.Op.sub q6 q9 q8
                            let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9
                              (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Op.subRow q6 q9 q8)
                            have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                              (@Tropic.Op.subRow q6 q9 _))
                            have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                            have q15 := Tropic.spot_intro q6 q11 4 (Tropic.Step.zero q6) 11 rfl rfl
                            have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                            have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 (Tropic.Step.of_zero _ _ false q16)
                            have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 11 4)) q17
                            have q20 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                            let q27 := Tropic.Step.one q6
                            let q29 := q2.bar
                            have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q29 q27) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                            have q31 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q29 q27 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                            have q54 := fun (q1 : ¬AlmostLE q3 x y) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q28) q31 :); have q39 := (fun (q33 : ¬Tropic.Good q6 false false q10) => have q34 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q33 :);
                              have q35 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                              (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _
                              (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))) _ q36 :); (Tropic.Lin.finish q6 q11 false q9 true
                              (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q37 0
                              (@Tropic.checked q6 q11 _ 11 rfl rfl) q32 :) :); have q41 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q32 (Classical.byContradiction q39) :);
                              have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q41 :); have q46 := (fun (q23 : ¬Tropic.Cmp q6 q7 q9 q8) => have q24 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                              (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q42 :);
                              have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ q12) _ q43 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q44 0
                              (@Tropic.checked q6 q11 _ 11 rfl rfl) q32 :) :); have q49 := (fun (q22 : Tropic.Good q6 true false q8) => have q47 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q6 x y) h) :);
                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 q47 :) :); have q51 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :);
                              (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                              (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                              (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q49 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 :);
                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q52 (Classical.byContradiction q39) :)
                            exact Classical.byContradiction q54))
  apply ((b.sends_ev hs hy).comp (b.sends_vx j)).eq (b.sends_ev hs hx)
  rw [z.ev_vx hs (b.pass j),z.ver_one hs,Hom.id_comp]

instance cold : ColdPage b.paper where
  ev_self hs := (b.sends_ev hs hs.mu).self (z.ev_self hs)
  ev_pi_dim_mass hx := b.paper.cold_balance b.paper.dim_V_mass b.band b.swing b.evap hx
  br_one hs := (b.sends_br hs (show b.paper.CheapB 1 by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 _
                                                         let q2 := (paper b).toParams
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         have q7 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v (Params.d q2)) (Params.priceB q2 1) (Tropic.Step.one q5)) => Tropic.Step.cmp_z _ _ _ _ q3 (Params.priceB_one q2)
                                                         have q8 := fun (q1 : ¬Params.CheapB q2 1) => q1 (Classical.byContradiction q7)
                                                         exact Classical.byContradiction q8))).self (z.br_one hs)
  br_add hs a d := (b.sends_br hs (a.add d)).eq ((b.sends_br hs a).add (b.sends_br hs d))
    (z.br_add hs (b.cheapB a) (b.cheapB d))
  br_mul hs a d := (b.sends_br hs (a.mul d)).eq ((b.sends_br hs a).comp (b.sends_br hs d))
    (z.br_mul hs (b.cheapB a) (b.cheapB d))
  br_full hs a f := (b.sends_br hs a).auto (z.br_full hs (b.cheapB a) f).1
  ev_vx hs j := ((b.sends_ev hs j.right).comp (b.sends_vx j)).eq
    ((b.sends_br hs ((b.paper.cheapB_vert _).mpr j.cheap)).comp (b.sends_ev hs j.left))
    (z.ev_vx hs (b.pass j))
  res_ev := b.band
  res_br hs ht a := ((b.sends_res hs ht).comp (b.sends_br hs a)).eq
    ((b.sends_br (hs.mono ht) a).comp (b.sends_res hs ht))
    (z.res_br hs ht (b.cheapB a))
  rad_on hs := fan (leg := by rename_i p4_1 p4_2; exact fun I => Plot.app (Plates.legal_rad (paper b) I) (legal_auto p4_2 I)) (z.rad_on hs) (b.sends_rad hs)
  rad_rank_mass hs c := ((b.fx (b.slim hs.mu)).shade (z.rad_on hs) (b.sends_rad hs)
    c.2.1).trans (by rw [(b.syncU.cold hs).tight c,(b.syncL.cold hs).tight c,← sub_mul]; rfl)
  res_rad hs ht a := ((b.sends_res hs ht).comp (b.sends_rad hs a)).eq
    ((b.sends_rad (hs.mono ht) a).comp (b.sends_res hs ht)) (z.res_rad hs ht a)
  rad_br hs d a := ((b.sends_rad hs a).comp (b.sends_br hs d)).eq
    ((b.sends_br hs d).comp (b.sends_rad hs a)) (z.rad_br hs (b.cheapB d) a)

end Span

end OAI.NumberTheory.RankCircuits.Square
