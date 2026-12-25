-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain)

variable [ColdPage z]

theorem ev_small {s x} (hs : z.Live s) (hx : z.Width x) (h : x ≤ₐ[z.sharp.v] s.mu) :
    z.ev s x = z.vx x s.mu 1 := by
  have e := z.ev_vx hs (hx.pass hs.mu h)
  rw [z.ev_self hs, z.ver_one hs, Hom.id_comp, Hom.id_comp] at e
  exact e.symm

theorem ev_inj_small [SectionPage z] {s x} (hs : z.Live s) (hx : z.Width x) (h : x ≤ₐ[z.sharp.v] s.mu) :
    (z.ev s x).Injective := by
  rw [z.ev_small hs hx h]
  exact z.vx_inc_inj (hx.pass hs.mu h)

theorem ev_large {s x} (hs : z.Live s) (hx : z.Width x) (h : s.mu ≤ₐ[z.sharp.v] x) :
    (z.ev s x).comp (z.vx s.mu x 1) = Hom.id _ := by
  rw [z.ev_vx hs (hs.mu.pass hx h), z.ver_one hs, Hom.id_comp]
  exact z.ev_self hs

theorem ev_surj_large {s x} (hs : z.Live s) (hx : z.Width x) (h : s.mu ≤ₐ[z.sharp.v] x) :
    (z.ev s x).Surjective := by
  intro _ a
  exact ⟨_, by simpa using Hom.congr (z.ev_large hs hx h) a⟩

theorem res_eq {s t} (hs : z.Live s) (ht : t ≤ s) :
    z.res s t = z.ev t s.mu := by
  rw [← z.res_ev hs ht hs.mu, z.ev_self hs, Hom.comp_id]

theorem res_self {s} (hs : z.Live s) : z.res s s = Hom.id _ :=
  (z.res_eq hs le_rfl).trans (z.ev_self hs)

theorem res_comp {s t u} (hs : z.Live s) (ht : t ≤ s) (hu : u ≤ t) :
    (z.res t u).comp (z.res s t) = z.res s u := by
  rw [z.res_eq hs ht, z.res_eq hs (hu.trans ht)]
  exact z.res_ev (hs.mono ht) hu hs.mu

theorem res_surj {s t} (hs : z.Live s) (ht : t ≤ s) : (z.res s t).Surjective := by
  intro _ a
  have e := z.res_ev hs ht (hs.mono ht).mu
  rw [z.ev_self (hs.mono ht)] at e
  exact ⟨_, by simpa using Hom.congr e a⟩

variable [SectionPage z]

omit [ColdPage z] in
theorem dim_X_mass {s} (hs : z.Live s) : (z.X s).dim = z.unit * z.G.res s.mu :=
  z.dim_V_mass hs.mu

section
variable {x} {I : NSA.Obj.{0}} [z.G.Small I] {s : I → Slot}
variable (hx : z.Width x) (leg : Legal s) (hs : ∀ i, z.Live (s i))
variable (apart : ∀ i j, i ≠ j → (s i).Apart (s j))
include hx leg hs apart

theorem ev_pi_inj (h : z.G.res x ≤ Scale.sum (fun i => z.G.res (s i).mu)) :
    (Hom.pi (fun i => z.ev (s i) x)).Injective := by
  rw [Hom.injective_iff_dim_le_rank, Hom.rank, z.ev_pi_dim_mass hx leg hs apart,
    z.dim_V_mass hx, min_eq_left h]

theorem ev_pi_surj (h : Scale.sum (fun i => z.G.res (s i).mu) ≤ z.G.res x) :
    (Hom.pi (fun i => z.ev (s i) x)).Surjective := by
  rw [Hom.surjective_iff_dim_le_rank, Hom.rank, z.ev_pi_dim_mass hx leg hs apart,
    min_eq_right h, HX.Obj.dim_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (leg J) ‹Plot x›)) (fun i => z.X (s i))]
  rw [← Scale.sum_mul (G := z.G) (I := I)]
  · exact le_of_eq (congrArg Scale.sum (funext (fun i => z.dim_X_mass (hs i))))
  exact Scale.legal_res_of_mod (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
    (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
    (leg J) ‹Plot x›))))))) (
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
                                                        let q27 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q22) (Tropic.fork q6 2 (fun h => q14)
                                                                                           fun h => q19)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q23) fun h => q23) (Tropic.fork q6 6 (fun h => q24) fun h =>
                                                                                           Tropic.Step.cost q6 q24))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q25) fun h => Tropic.Step.cost q6 q25) (Tropic.fork q6 10
                                                          (fun h => q8) fun h => q26)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q26) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6
                                                          (Scale.v q4)) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q14 q23) fun h => Tropic.Op.sub q6 q9 q19)))) }
                                                        have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 q22 13 rfl rfl)
                                                          (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) (Tropic.Step.prod_nz q6 q14 q19 q22 rfl q17 q21)
                                                        let q29 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26
                                                        have q30 := Tropic.Mag.leftMark q6 q29 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26 (Tropic.Mag.rootMark q6 q29)
                                                        have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                                                        have q32 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
                                                        have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 4 _ 13 rfl rfl) q32
                                                        have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q28) _ q33
                                                        have q35 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                        have q36 := Tropic.spot_intro q6 q27 4 (Tropic.Step.cost q6 q23) 13 rfl rfl
                                                        let q37 := Tropic.Step.two q6
                                                        have q38 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q6 q29)
                                                        have q41 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q14 q23)) (Tropic.Op.leSub q6 q14 q23) (And.right (And.right (hs i)))
                                                        have q42 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q27 15 _ 13 rfl rfl) q41
                                                        have q46 := fun (q39 : ¬Tropic.Promo q6 true q14 q23) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q39 :);
                                                          have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q42 :);
                                                          have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q27 _ q14 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 15 _ 13 rfl rfl) q23 _
                                                          (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) (@Tropic.Op.subRow q6 q14 q23))) _ q43 :);
                                                          (Tropic.Lin.finish q6 q27 true q14 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q44 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos
                                                          (s i))) :)
                                                        have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                                                        have q48 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q47 q17 (Tropic.Mag.twoMark q6 q29)
                                                        have q50 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) q19 _
                                                          (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q19)))
                                                        have q54 := fun (q52 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q9) (Slot.ell_lt (s i)) (@Iff.mpr _ _
                                                          (@Tropic.Op.leSub q6 q9 q19) (@Tropic.Step.sign_cover q6 _ q52))
                                                        have q55 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) (Classical.byContradiction q54)
                                                        have q58 := fun (q49 : ¬Tropic.Cmp q6 q37 q19 q9) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) q49 :);
                                                          have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q51 (Tropic.Pack.spot (Nat.pow 13 16)) q55 :);
                                                          (Tropic.Lin.finish q6 q27 true q19 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q56) 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _
                                                          (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (s i)))) :)
                                                        have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (Classical.byContradiction q58) q21
                                                          (Tropic.Mag.twoMark q6 q29)
                                                        have q60 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59)
                                                        have q61 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                        have q63 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q24 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                        have q64 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl)
                                                        have q65 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q29 _ q24 q31)
                                                        have q66 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                        have q67 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 6 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q24)
                                                          (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q6 q29)
                                                        have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q64) _ (Tropic.Mag.plus _ _ _ _ q65 _ q67)
                                                        have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 6 q24 13 rfl rfl) q63 q12 _ q68
                                                          (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                        have q70 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q25 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                        have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q64) _ (@Tropic.Mag.plus q6 q27 q29 _ (@Tropic.Mag.marked q6 q27 q29 q25 _ (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl)
                                                          (@Tropic.Mag.rightMark q6 q29 _ q25 (Tropic.Mag.leftMark _ _ _ _ q30))) _ (@Tropic.Mag.weak q6 q27 q29 q37 q25 _ (Tropic.spot_intro q6 q27 8 q25 13 rfl rfl) _ _
                                                          (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q25) (@Tropic.Step.cmp_z q6 q24 q25 q9 q70) (Tropic.Mag.twoMark q6 q29)))
                                                        have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q25 13 rfl rfl) q70 q12 _ q71
                                                          (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                        have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                          (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q29 _ q11 q30)
                                                        have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                          (@Params.gaps_d q2))) q12 _ q74 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                        have q76 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                        have q77 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q26 q9) (@Iff.refl _) (And.left (And.right q76))
                                                        have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q64) _ (@Tropic.Mag.plus q6 q27 q29 _ (@Tropic.Mag.marked q6 q27 q29 q26 _ (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl)
                                                          (@Tropic.Mag.rightMark q6 q29 _ q26 (Tropic.Mag.rootMark q6 q29))) _ (@Tropic.Mag.weak q6 q27 q29 q37 q26 _ (Tropic.spot_intro q6 q27 11 q26 13 rfl rfl) _ _
                                                          (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q26) (@Tropic.Step.cmp_z q6 q11 q26 q9 q77) (Tropic.Mag.twoMark q6 q29)))
                                                        have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 11 q26 13 rfl rfl) q77 q12 _ q78
                                                          (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                        have q81 := Tropic.Mag.weak _ _ _ q37 _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                          (@Tropic.Step.cmp_z q6 q26 _ q9 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q76)))) (Tropic.Mag.twoMark q6 q29)
                                                        have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q27 q29 _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 q29 _ q23
                                                          (Tropic.Mag.leftMark _ _ _ _ q31))) _ q81
                                                        have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q64) _ q82
                                                        have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                          (And.right q76))) q12 _ q83 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                        have q86 := fun (q1 : ¬Scale.Mod q4 (Slot.mu (s i))) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _
                                                          (Tropic.spot_intro q6 q27 1 q22 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q34 _ q60) q61 :); have q73 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q69) q72 :);
                                                          have q80 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q75) q79 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q84) :)
                                                        exact Classical.byContradiction q86))

end

omit [SectionPage z] in
theorem ev_pair_dim_mass {s t x} (hs : z.Live s) (ht : z.Live t)
    (hx : z.Width x) (apart : s.Apart t) :
    ((z.ev s x).pair (z.ev t x)).rank =
      z.unit * min (z.G.res x) (z.G.res s.mu + z.G.res t.mu) := by
  let F (i : fixed Bool) : Slot := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Bool) × Stamp) × Stamp) (fun ρ => Stamp) (fun ρ => if (delta% (delta% (delta% ρ.1).1).2) = true then (delta% (delta% ρ.1).2) else (delta% ρ.2))
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Bool) × Stamp) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((_ : PUnit.{1}) × Bool) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Bool)
    (fixed Bool) Transfer.Prog.empty i) t) s) (fixed Stamp) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 i q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ i _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 t q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                          (fixed Stamp) _ t _ q4 q8 q5 :); have q12 := (fun (q6 : ShelfModel.Sample → Stamp) (q7 : Rep q1 s q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q6 q9 q7 :);
                                          have q11 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => if ρ.1.1.2 = true then ρ.1.2 else ρ.2) _ (fixed Stamp) _ q10 (@Transfer.tr_std q1 Type Stamp) :); (Transfer.doneBase q1 _ q11 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q14 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q16 :)
                                        exact Transfer.doneClose _ _ q18))
  have leg : Legal F := by unfold F; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × Bool) × Stamp) × Stamp) (fun ρ => Stamp) (fun ρ => if ρ.1.1.2 = true then ρ.1.2 else ρ.2)
                             (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Bool) × Stamp) (fun ρ => Stamp) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Bool) (fun ρ => Stamp) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Bool)
    (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto t J)) (legal_auto s J))
  have hs' : F (std false) = s := by (suffices q0 : ∀ {t s : Stamp}, (if false = true then t else s) = s from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q23 := fun (q6 : ShelfModel.Stage) => have q21 := (fun (q7 : ShelfModel.Sample → Bool) (q8 : Rep q6 (std false) q7) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _
                                           (std false) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q19 := (fun (q9 : ShelfModel.Sample → Stamp) (q10 : Rep q6 t q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                           (fixed Stamp) _ t _ q9 q13 q10 :); have q17 := (fun (q11 : ShelfModel.Sample → Stamp) (q12 : Rep q6 s q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                           (fixed Stamp) _ s _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => if ρ.1.1.2 = true then ρ.1.2 else ρ.2) _ (fixed Stamp) _ q15 (@Transfer.tr_std q6 Type Stamp) :);
                                           (Transfer.doneBase q6 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stamp) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stamp) q19 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Bool) q21 :)
                                         have q35 := fun (q1 : ShelfModel.Stage) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ (std false) _ (fun i => false) (@Transfer.Prog.models_empty q1)
                                           (@Transfer.tr_std q1 Bool false) :); have q33 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 t q2) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                           (fixed Stamp) _ t _ q2 q24 q3 :); have q31 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 s q4) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q4 q25 q5 :);
                                           have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 q28) (q4 q28) :); have q30 := (Transfer.finish _ _
                                           (Transfer.tr_eq _ _ _ _ _ _ q27 q5) q29 :); (Transfer.doneBase q1 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q31 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q33 :)
                                         exact Transfer.doneClose _ _ q35); clear s t hs ht apart F leg; intro t s); rfl
  have ht' : F (std true) = t := by (suffices q0 : ∀ {t s : Stamp}, (if true = true then t else s) = t from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q23 := fun (q6 : ShelfModel.Stage) => have q21 := (fun (q7 : ShelfModel.Sample → Bool) (q8 : Rep q6 (std true) q7) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _
                                          (std true) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q19 := (fun (q9 : ShelfModel.Sample → Stamp) (q10 : Rep q6 t q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                          (fixed Stamp) _ t _ q9 q13 q10 :); have q17 := (fun (q11 : ShelfModel.Sample → Stamp) (q12 : Rep q6 s q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                          (fixed Stamp) _ s _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => if ρ.1.1.2 = true then ρ.1.2 else ρ.2) _ (fixed Stamp) _ q15 (@Transfer.tr_std q6 Type Stamp) :);
                                          (Transfer.doneBase q6 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stamp) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stamp) q19 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Bool) q21 :)
                                        have q35 := fun (q1 : ShelfModel.Stage) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ (std true) _ (fun i => true) (@Transfer.Prog.models_empty q1)
                                          (@Transfer.tr_std q1 Bool true) :); have q33 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 t q2) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                          (fixed Stamp) _ t _ q2 q24 q3 :); have q31 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 s q4) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q4 q25 q5 :);
                                          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 q28) (q4 q28) :); have q30 := (Transfer.finish _ _
                                          (Transfer.tr_eq _ _ _ _ _ _ q27 q3) q29 :); (Transfer.doneBase q1 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q31 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q33 :)
                                        exact Transfer.doneClose _ _ q35); clear s t hs ht apart F leg hs'; intro t s); rfl
  have cases' (i : fixed Bool) : i = std false ∨ i = std true := by
    (suffices q0 : ∀ (i : Bool), i = false ∨ i = true from (by
        set_option backward.isDefEq.respectTransparency false in
        have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 i q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 Bool false) :);
          have q5 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 Bool true) :); have q7 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q4 q5) (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q8 :)
        exact Transfer.doneClose _ _ q10); clear i; intro i); cases i <;> simp
  have live (i) : z.Live (F i) := by
    rcases cases' i with rfl|rfl <;> simpa [hs',ht']
  have ap (i j) (h : i ≠ j) : (F i).Apart (F j) := by
    rcases cases' i with rfl|rfl <;> rcases cases' j with rfl|rfl
    · exact (h rfl).elim
    · rwa [hs',ht']
    · rw [hs',ht']; exact Or.symm apart
    · exact (h rfl).elim
  have d := z.ev_pi_dim_mass hx leg live ap
  have leg' : Legal (fun i => z.G.res (F i).mu) :=
    Scale.legal_res_of_mod (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
      (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
      (leg J) ‹Plot x›))))))) (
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
                                                    let q14 := Slot.t (F i)
                                                    let q15 := Tropic.Step.zero q6
                                                    have q17 := fun (q13 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos (F i))
                                                      (Tropic.Step.of_zero q6 q14 true q13)
                                                    let q19 := HB.ell (Slot.I (F i))
                                                    have q21 := fun (q18 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (F i)))
                                                      (Tropic.Step.of_zero q6 q19 true q18)
                                                    let q22 := q14 * Slot.ell (F i)
                                                    let q23 := Params.slotCap q2
                                                    let q24 := Params.floorWide q2
                                                    let q25 := Scale.v (Params.d q2)
                                                    let q26 := Scale.v q3.h
                                                    let q27 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q22) (Tropic.fork q6 2 (fun h => q14)
                                                                                       fun h => q19)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q23) fun h => q23) (Tropic.fork q6 6 (fun h => q24) fun h =>
                                                                                       Tropic.Step.cost q6 q24))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q25) fun h => Tropic.Step.cost q6 q25) (Tropic.fork q6 10
                                                      (fun h => q8) fun h => q26)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q26) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 (Scale.v q4))
                                                      (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q14 q23) fun h => Tropic.Op.sub q6 q9 q19)))) }
                                                    have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 q22 13 rfl rfl) (@Eq.refl
                                                      (NSA.Obj.El (fixed ℝ)) q22) (Tropic.Step.prod_nz q6 q14 q19 q22 rfl q17 q21)
                                                    let q29 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26
                                                    have q30 := Tropic.Mag.leftMark q6 q29 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q23) q24) q25) q11) q26 (Tropic.Mag.rootMark q6 q29)
                                                    have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                                                    have q32 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
                                                    have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 4 _ 13 rfl rfl) q32
                                                    have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q28) _ q33
                                                    have q35 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                    have q36 := Tropic.spot_intro q6 q27 4 (Tropic.Step.cost q6 q23) 13 rfl rfl
                                                    let q37 := Tropic.Step.two q6
                                                    have q38 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q6 q29)
                                                    have q41 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q14 q23)) (Tropic.Op.leSub q6 q14 q23) (And.right (And.right (live i)))
                                                    have q42 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q27 15 _ 13 rfl rfl) q41
                                                    have q46 := fun (q39 : ¬Tropic.Promo q6 true q14 q23) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q39 :);
                                                      have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q42 :);
                                                      have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q27 _ q14 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 15 _ 13 rfl rfl) q23 _
                                                      (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) (@Tropic.Op.subRow q6 q14 q23))) _ q43 :);
                                                      (Tropic.Lin.finish q6 q27 true q14 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q44 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q15 q14) (Slot.t_pos (F i))) :)
                                                    have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                                                    have q48 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 2 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 5 q23 13 rfl rfl) q47 q17 (Tropic.Mag.twoMark q6 q29)
                                                    have q50 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) q19 _
                                                      (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q19)))
                                                    have q54 := fun (q52 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q6 q19 q9) (Slot.ell_lt (F i)) (@Iff.mpr _ _
                                                      (@Tropic.Op.leSub q6 q9 q19) (@Tropic.Step.sign_cover q6 _ q52))
                                                    have q55 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) (Classical.byContradiction q54)
                                                    have q58 := fun (q49 : ¬Tropic.Cmp q6 q37 q19 q9) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) q49 :);
                                                      have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q51 (Tropic.Pack.spot (Nat.pow 13 16)) q55 :);
                                                      (Tropic.Lin.finish q6 q27 true q19 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q56) 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _
                                                      (Tropic.Op.ltNot q6 q15 q19) (HB.ell_pos (Slot.I (F i)))) :)
                                                    have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 3 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (Classical.byContradiction q58) q21
                                                      (Tropic.Mag.twoMark q6 q29)
                                                    have q60 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59)
                                                    have q61 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                    have q63 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q24 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                    have q64 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl)
                                                    have q65 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q29 _ q24 q31)
                                                    have q66 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                    have q67 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q27 6 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q24)
                                                      (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q6 q29)
                                                    have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q64) _ (Tropic.Mag.plus _ _ _ _ q65 _ q67)
                                                    have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 6 q24 13 rfl rfl) q63 q12 _ q68 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q70 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q25 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                    have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q64) _ (@Tropic.Mag.plus q6 q27 q29 _ (@Tropic.Mag.marked q6 q27 q29 q25 _ (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl)
                                                      (@Tropic.Mag.rightMark q6 q29 _ q25 (Tropic.Mag.leftMark _ _ _ _ q30))) _ (@Tropic.Mag.weak q6 q27 q29 q37 q25 _ (Tropic.spot_intro q6 q27 8 q25 13 rfl rfl) _ _
                                                      (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q25) (@Tropic.Step.cmp_z q6 q24 q25 q9 q70) (Tropic.Mag.twoMark q6 q29)))
                                                    have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q25 13 rfl rfl) q70 q12 _ q71 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                      (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q29 _ q11 q30)
                                                    have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (@Params.gaps_d q2))) q12 _ q74 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q76 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                    have q77 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q26 q9) (@Iff.refl _) (And.left (And.right q76))
                                                    have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q64) _ (@Tropic.Mag.plus q6 q27 q29 _ (@Tropic.Mag.marked q6 q27 q29 q26 _ (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl)
                                                      (@Tropic.Mag.rightMark q6 q29 _ q26 (Tropic.Mag.rootMark q6 q29))) _ (@Tropic.Mag.weak q6 q27 q29 q37 q26 _ (Tropic.spot_intro q6 q27 11 q26 13 rfl rfl) _ _
                                                      (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q26) (@Tropic.Step.cmp_z q6 q11 q26 q9 q77) (Tropic.Mag.twoMark q6 q29)))
                                                    have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 11 q26 13 rfl rfl) q77 q12 _ q78 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q81 := Tropic.Mag.weak _ _ _ q37 _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                      (@Tropic.Step.cmp_z q6 q26 _ q9 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q76)))) (Tropic.Mag.twoMark q6 q29)
                                                    have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q27 q29 _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 q29 _ q23
                                                      (Tropic.Mag.leftMark _ _ _ _ q31))) _ q81
                                                    have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q64) _ q82
                                                    have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (And.right q76))) q12 _ q83 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                                    have q86 := fun (q1 : ¬Scale.Mod q4 (Slot.mu (F i))) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _
                                                      (Tropic.spot_intro q6 q27 1 q22 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q34 _ q60) q61 :); have q73 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q69) q72 :);
                                                      have q80 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q75) q79 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q84) :)
                                                    exact Classical.byContradiction q86))
  have univ : HFinset.univ (fixed Bool) = insert (std false) (insert (std true) ∅) := by
    (suffices q0 : ∀ (capture : Finite Bool), @Eq (Finset Bool) (@Finset.univ Bool (@Fintype.ofFinite Bool (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Bool⟩, capture⟩))) (@insert Bool (Finset Bool) (@Finset.instInsert Bool (fun a b =>
       Classical.propDecidable (a = b))) false (@insert Bool (Finset Bool) (@Finset.instInsert Bool (fun a b => Classical.propDecidable (a = b))) true ∅)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q2 := fixed Bool
        have q6 := @HFinset.univ._proof_2 _ (@instHFiniteFixedOfFinite _ Bool.instFinite)
        let q9 : (NSA.Obj.El (HFinset q2)) := ∅
        have q10 := @HFinset.instInsertEl._proof_1 q2 (std false) (insert (std true) q9)
        have q17 := @instHFiniteFixedOfFinite _ Bool.instFinite
        have q23 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.tr_fact (IsHFinite q2) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
          (@Transfer.tr_std q1 Type Bool))) :); have q21 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Finite Bool) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => Bool)
          (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type Bool) :); have q8 := (@Transfer.Prog.models_assumeProof q4.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty q2) (@instHFiniteFixedOfFinite _ Bool.instFinite) (fun i => ⟨PUnit.unit, Bool⟩) q5 q7 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instEmptyCollectionEl._proof_1 q2) _ q7 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q2 _ (std true) _ (fun i => true) q7 (@Transfer.tr_std q4.stage Bool true) :); have q13 := (Transfer.Prog.models_push _
          (fun ρ => Finset ρ.1.2) (HFinset q2) _ q9 _ (fun i => ∅) q12 q11 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instInsertEl._proof_1 q2 (std true) q9) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.2) q2 _ (std false) _ (fun i => false) q7 (@Transfer.tr_std q4.stage Bool false) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset q2) _ (insert (std true) q9) _ (fun (i : ShelfModel.Sample) =>
          @insert Bool (Finset Bool) (@Finset.instInsert Bool (fun a b => Classical.propDecidable (a = b))) true ∅) q15 q14 :); have q18 := (Transfer.tr_eq _ _ (HFinset.univ q2) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q8)
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q16) :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 (q5 q19)) :); (Transfer.doneBase q4.stage _ q20 :) :);
          (Transfer.dischargeProof _ _ _ (id (@instHFiniteFixedOfFinite _ Bool.instFinite)) _ q3 q21 :)
        exact Transfer.doneClose _ _ q23); intro capture); ext i; cases i <;> simp
  have eq {s t : HFinset (fixed Bool)} [z.G.Light s] [z.G.Light t] (e : s = t)
      (f : fixed Bool → z.G.R) : Scale.sumOn s f = Scale.sumOn t f := by subst t; rfl
  have n1 : std false ∉ insert (std true) (∅ : HFinset (fixed Bool)) := by (suffices q0 : @Not (@Membership.mem Bool (Finset Bool) _ (@insert Bool (Finset Bool) (@Finset.instInsert Bool (fun a b => Classical.propDecidable
                                                                              (a = b))) true ∅) false) from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                               have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Bool
                                                                               have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q1 q2
                                                                               have q4 := @HFinset.instInsertEl._proof_1 (fixed Bool) (std true) ∅
                                                                               have q5 := @HFinset.instEmptyCollectionEl._proof_1 (fixed Bool)
                                                                               have q6 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                                               have q7 := Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed Bool) _ (std true) _ (fun i => true) q3 q6
                                                                               have q8 := Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset (fixed Bool)) _ ∅ _ (fun i => ∅) q7 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q3)
                                                                               have q9 := Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed Bool)) _ (insert (std true) ∅) _ (fun (i : ShelfModel.Sample) => @insert Bool
                                                                                 (Finset Bool) (@Finset.instInsert Bool (fun a b => Classical.propDecidable (a = b))) true ∅) q3 (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q8)
                                                                               have q10 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                                                               have q11 := Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed Bool) _ (std false) _ (fun i => false) q9 q10
                                                                               have q12 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q11
                                                                               exact Transfer.finish _ _ (Transfer.tr_not _ _ q12) (fun (q13 : ShelfModel.Sample) => q0))); simp
  have n2 : std true ∉ (∅ : HFinset (fixed Bool)) := by (suffices q0 : @Not (@Membership.mem Bool (Finset Bool) _ ∅ true) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                            have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Bool
                                                            have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q1 q2
                                                            have q4 := @HFinset.instEmptyCollectionEl._proof_1 (fixed Bool)
                                                            have q5 := Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset (fixed Bool)) _ ∅ _ (fun i => ∅) q3 (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q3)
                                                            have q6 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                                            have q7 := Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed Bool) _ (std true) _ (fun i => true) q5 q6
                                                            have q8 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q7
                                                            exact Transfer.finish _ _ (Transfer.tr_not _ _ q8) (fun (q9 : ShelfModel.Sample) => q0))); simp
  rw [Scale.sum, eq univ,
    Scale.sumOn_insert _ n1 leg', Scale.sumOn_insert _ n2 leg',
    Scale.sumOn_empty leg', add_zero, hs', ht'] at d

  let f i := z.ev (F i) x
  have ker : (Hom.pi f).ker = ((z.ev s x).pair (z.ev t x)).ker := by
    ext a
    rw [Hom.mem_ker, Hom.mem_ker, Hom.pair_apply]
    have h : Hom.pi f a = 0 ↔ ∀ i, f i a = 0 := by
      constructor
      · intro h i
        rw [← Hom.eval_pi (hA := by exact fun I => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (leg J) ‹Plot x›))
          (hf := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_ev z J) (Plot.app (leg J) ‹Plot x_1›)) (legal_auto x J)) (f := f), h]; simp
      · intro h
        ext i
        rw [Hom.eval_pi (hA := by exact fun I => plot_fun fun J r x a => Plot.app (Sheets.legal_X z.toSheets J) (Plot.app (leg J) ‹Plot x›))
          (hf := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_ev z J) (Plot.app (leg J) ‹Plot x_1›)) (legal_auto x J)) (f := f), h]; simp
    rw [h]
    simp [HX.Obj.El.ext_iff]
    constructor
    · intro h
      exact ⟨by rw [← hs']; exact h _, by rw [← ht']; exact h _⟩
    · rintro ⟨a,b⟩ i
      rcases cases' i with rfl|rfl
      · rw [← hs'] at a; exact a
      · rw [← ht'] at b; exact b
  rw [← d, Hom.rank]
  apply add_left_cancel (a := (Hom.pi f).ker.dim)
  rw [Hom.dim_ker_add_range, ker, Hom.dim_ker_add_range]

set_option maxHeartbeats 4000000 in
theorem ev_pair_inj {s t x} (hs : z.Live s) (ht : z.Live t)
    (hx : z.Width x) (apart : s.Apart t)
    (h : x ≤ₐ[z.G.v] s.mu + t.mu) :
    ((z.ev s x).pair (z.ev t x)).Injective := by
  rw [Hom.injective_iff_dim_le_rank, z.ev_pair_dim_mass hs ht hx apart, z.dim_V_mass hx]
  exact mul_le_mul_of_nonneg_left (le_min le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := z.toParams
                                                      let q3 := q2.toSettings
                                                      let q4 := q3.G
                                                      let q5 := Scale.res q4 x
                                                      let q6 := Scale.res q4 (Slot.mu s)
                                                      let q7 := Scale.res q4 (Slot.mu t)
                                                      let q8 := q6 + q7
                                                      have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                      let q12 := Scale.v q4
                                                      let q13 := Tropic.Step.one q11
                                                      let q15 := Scale.R.val q6
                                                      let q16 := Slot.mu s - q15
                                                      let q18 := Scale.R.val q5
                                                      let q19 := Scale.R.val q7
                                                      let q20 := q15 + q19
                                                      let q21 := Tropic.Op.sub q11 q18 q20
                                                      let q22 := HB.ell (Slot.I s)
                                                      let q23 := Params.slotCap q2
                                                      let q24 := Scale.v q3.r
                                                      let q25 := Params.floorWide q2
                                                      let q26 := Scale.v (Params.d q2)
                                                      let q27 := q3.bar
                                                      let q28 := Scale.v q3.h
                                                      let q29 := x - q18
                                                      let q30 := Slot.mu t - q19
                                                      let q31 := Tropic.Op.sub q11 (Slot.t t) q23
                                                      let q32 := HB.ell (Slot.I t)
                                                      let q33 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                      have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q35 := Tropic.Op.sub q11 (Scale.v ⊥) q33
                                                      let q36 := Tropic.Op.sub q11 2 q24
                                                      let q37 := Tropic.Op.sub q11 (Slot.t s) q23
                                                      let q38 : (Tropic.Basis q11) := { base := 31, env := Tropic.fork q11 20 (Tropic.fork q11 9 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h =>
                                                                                          Slot.t s * Slot.ell s) (Tropic.fork q11 2 (fun h => Slot.t s) (Tropic.fork q11 3 (fun h => q22) fun h => Tropic.Step.cost q11 q23)))
                                                                                          (Tropic.fork q11 6 (Tropic.fork q11 5 (fun h => q23) fun h => Tropic.Step.cost q11 q24) (Tropic.fork q11 7 (fun h => q24) (Tropic.fork q11 8 (fun h =>
                                                                                          q25) fun h => Tropic.Step.cost q11 q25)))) (Tropic.fork q11 14 (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q26) fun h =>
                                                                                          Tropic.Step.cost q11 q26) (Tropic.fork q11 12 (fun h => q27) (Tropic.fork q11 13 (fun h => q28) fun h => Tropic.Step.cost q11 q28)))
                                                                                          (Tropic.fork q11 17 (Tropic.fork q11 15 (fun h => q12) (Tropic.fork q11 16 (fun h => Tropic.Step.cost q11 q12) fun h => q16)) (Tropic.fork q11 18
                                                                                          (fun h => q21) (Tropic.fork q11 19 (fun h => q15) fun h => q19))))) (Tropic.fork q11 31 (Tropic.fork q11 25 (Tropic.fork q11 22 (Tropic.fork q11 21
                                                        (fun h => q20) fun h => q18) (Tropic.fork q11 23 (fun h => Slot.t t * Slot.ell t) (Tropic.fork q11 24 (fun h => Slot.mu s + Slot.mu t) fun h => x - (Slot.mu s + Slot.mu t))))
                                                        (Tropic.fork q11 28 (Tropic.fork q11 26 (fun h => x) (Tropic.fork q11 27 (fun h => Tropic.Op.sub q11 (max (x - (Slot.mu s + Slot.mu t)) 0) (x - (Slot.mu s + Slot.mu t))) fun h => max
                                                        (x - (Slot.mu s + Slot.mu t)) 0)) (Tropic.fork q11 29 (fun h => q29) (Tropic.fork q11 30 (fun h => q30) fun h => q31)))) (Tropic.fork q11 36 (Tropic.fork q11 33 (Tropic.fork q11 32
                                                        (fun h => Slot.t t) fun h => q32) (Tropic.fork q11 34 (fun h => q33) (Tropic.fork q11 35 (fun h => 2) fun h => Tropic.Op.sub q11 q13 q22))) (Tropic.fork q11 39 (Tropic.fork q11 37
                                                        (fun h => Tropic.Op.sub q11 (Scale.v ⊥) 2) (Tropic.fork q11 38 (fun h => Scale.v ⊥) fun h => q35)) (Tropic.fork q11 40 (fun h => Tropic.Op.sub q11 q13 q32) (Tropic.fork q11 41
                                                        (fun h => q36) fun h => q37))))) }
                                                      have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q38 19 q15 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 20 q19 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 21 q20 31 rfl rfl)
                                                        (@Eq.refl (Hy ℝ) q20)
                                                      have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q38 18 q21 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 21 q20 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 22 q18 31 rfl rfl)
                                                        (Tropic.Op.subRow q11 q18 q20)
                                                      have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ (Tropic.Lin.rzNeg _ _ _ q40)
                                                      have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.rzPlus q11 q38 _ (@Tropic.Lin.radd q11 q38 _ _ (@Tropic.spot_intro q11 q38 1 _ 31 rfl rfl) _ _
                                                        (@Tropic.spot_intro q11 q38 23 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 24 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q38 _ _ (@Tropic.spot_intro q11 q38 25 _ 31 rfl rfl) _ _
                                                        (@Tropic.spot_intro q11 q38 24 _ 31 rfl rfl) x _ (@Tropic.spot_intro q11 q38 26 x 31 rfl rfl) (@Tropic.Op.subRow q11 x _)))
                                                      have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q38 _ (@Tropic.Lin.radd q11 q38 _ _ (@Tropic.spot_intro q11 q38 27 _ 31 rfl rfl) _ _
                                                        (@Tropic.spot_intro q11 q38 25 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 28 _ 31 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _ (@Tropic.Lin.rzNeg q11 q38 _
                                                        (@Tropic.Lin.radd q11 q38 q29 _ (@Tropic.spot_intro q11 q38 29 q29 31 rfl rfl) q18 _ (Tropic.spot_intro q11 q38 22 q18 31 rfl rfl) x _ (@Tropic.spot_intro q11 q38 26 x 31 rfl rfl)
                                                        (@Tropic.Op.subRow q11 x q18)))
                                                      have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.rzPlus q11 q38 _ (@Tropic.Lin.radd q11 q38 q16 _ (@Tropic.spot_intro q11 q38 17 q16 31 rfl rfl) q15 _
                                                        (Tropic.spot_intro q11 q38 19 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 1 _ 31 rfl rfl) (@Tropic.Op.subRow q11 _ q15)) _ (@Tropic.Lin.radd q11 q38 q30 _
                                                        (@Tropic.spot_intro q11 q38 30 q30 31 rfl rfl) q19 _ (Tropic.spot_intro q11 q38 20 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 23 _ 31 rfl rfl) (@Tropic.Op.subRow q11 _ q19)))
                                                      have q45 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q44)
                                                      let q48 := Scale.R.val q8
                                                      let q51 := Tropic.Step.two q11
                                                      let q61 := Scale.v q3.u
                                                      have q62 := @Iff.mp _ (¬Tropic.Cmp q11 q61 q27 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                      have q63 := Tropic.Step.cmp_link q11 q24 q27 q13 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q62)
                                                      let q69 := Tropic.Step.zero q11
                                                      have q70 := Tropic.Op.maxX q11 (x - (Slot.mu s + Slot.mu t)) q69
                                                      have q71 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q11 q38 27 _ 31 rfl rfl) q70
                                                      let q75 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q26 q24) q28) q12
                                                      have q76 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q75)
                                                      have q77 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q76)
                                                      have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q38 12 q27 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                        (Tropic.Step.cmp_z _ _ _ _ q62) q77
                                                      have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 12 q27 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (@Params.gaps_d q2))) q63 _ q78 (@Tropic.checked q11 q38 _ 31 rfl rfl)
                                                      have q80 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                      have q81 := @Iff.mp _ (¬Tropic.Cmp q11 q24 q28 q13) (@Iff.refl _) (And.left (And.right q80))
                                                      have q82 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl)
                                                      have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q75 _ q82) _ (@Tropic.Mag.plus q11 q38 q75 _ (@Tropic.Mag.marked q11 q38 q75 q28 _ (@Tropic.spot_intro q11 q38 14 _ 31 rfl rfl)
                                                        (@Tropic.Mag.rightMark q11 q75 _ q28 q76)) _ (@Tropic.Mag.weak q11 q38 q75 q51 q28 _ (Tropic.spot_intro q11 q38 13 q28 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 14 _ 31 rfl rfl)
                                                        (@Tropic.Step.cost_lb q11 q28) (@Tropic.Step.cmp_z q11 q24 q28 q13 q81) (@Tropic.Mag.twoMark q11 q75)))
                                                      have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 13 q28 31 rfl rfl) q81 q63 _ q83
                                                        (@Tropic.checked q11 q38 _ 31 rfl rfl)
                                                      have q85 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q38 16 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q75 _ q12 (Tropic.Mag.rootMark q11 q75))
                                                      have q86 := @Iff.mp _ (¬Tropic.Cmp q11 q28 q12 q13) (@Iff.refl _) (@And.right _ _ (And.right q80))
                                                      have q87 := Tropic.spot_intro q11 q38 16 (Tropic.Step.cost q11 q12) 31 rfl rfl
                                                      have q88 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q11 q38 15 q12 31 rfl rfl) _ _ q87 (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q11 q75)
                                                      have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q75 _ q82) _ (Tropic.Mag.plus _ _ _ _ q85 _ q88)
                                                      have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 15 q12 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (And.right q80))) q63 _ q89 (@Tropic.checked q11 q38 _ 31 rfl rfl)
                                                      have q91 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q84) q90
                                                      have q93 := fun (q74 : ¬Tropic.Cmp q11 q12 x q13) => have q92 := (Tropic.Mag.joinOut _ _ _ _ q91 (@Tropic.Mag.forceOut q11 q38 q75 q12 q13 _
                                                        (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) x _ (@Tropic.spot_intro q11 q38 26 x 31 rfl rfl) q74 q63 _ (@Tropic.Mag.weak q11 q38 q75 q26 x _
                                                        (@Tropic.spot_intro q11 q38 26 x 31 rfl rfl) q13 _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) (@And.right _ _ hx) (@Tropic.Step.cmp_z q11 q12 x q13 q74)
                                                        (@Tropic.Mag.leftMark q11 q75 q26 q24 (Tropic.Mag.leftMark _ _ _ _ q76))) (@Tropic.checked q11 q38 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q92 :)
                                                      have q94 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 x) (Classical.byContradiction q93)
                                                      have q95 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q29) (@Iff.refl _) q94
                                                      have q103 := Tropic.spot_intro q11 q38 23 (Slot.t t * Slot.ell t) 31 rfl rfl
                                                      have q104 := Tropic.spot_intro q11 q38 32 (Slot.t t) 31 rfl rfl
                                                      have q107 := fun (q105 : Tropic.Good q11 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q11 true true (Slot.t t)) (Tropic.Op.ltNot q11 q69 (Slot.t t)) (Slot.t_pos t)
                                                        (Tropic.Step.of_zero q11 (Slot.t t) true q105)
                                                      have q110 := fun (q108 : Tropic.Good q11 false false q32) => @Iff.mp (0 < q32) (¬Tropic.Good q11 true true q32) (Tropic.Op.ltNot q11 q69 q32) (HB.ell_pos (Slot.I t))
                                                        (Tropic.Step.of_zero q11 q32 true q108)
                                                      have q111 := Tropic.Step.prod_nz q11 (Slot.t t) q32 (Slot.t t * Slot.ell t) rfl q107 q110
                                                      have q112 := Tropic.Mag.ofMul _ _ _ _ q104 _ _ (Tropic.spot_intro q11 q38 33 q32 31 rfl rfl) _ _ q103 rfl q111
                                                      let q113 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q23) q25) q26) q24) q28
                                                      have q114 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q113 _ q24 (@Tropic.Mag.leftMark q11 q113 _ q28 (@Tropic.Mag.rootMark q11 q113)))
                                                      have q115 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q114)
                                                      have q116 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q38 4 _ 31 rfl rfl) q115
                                                      have q117 := @Iff.mp _ (¬Tropic.Cmp q11 q61 q23 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                      have q118 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q11 q38 5 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 4 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q23)
                                                        (Tropic.Step.cmp_z _ _ _ _ q117) (Tropic.Mag.twoMark q11 q113)
                                                      have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q112) _ (Tropic.Mag.plus _ _ _ _ q116 _ q118)
                                                      have q121 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q38 35 2 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.Op.castRow q11 2)
                                                      have q122 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q38 _ (@Tropic.Lin.radd q11 q38 _ _ (@Tropic.spot_intro q11 q38 36 _ 31 rfl rfl) q22 _
                                                        (Tropic.spot_intro q11 q38 3 q22 31 rfl rfl) q13 _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) (@Tropic.Op.subRow q11 q13 q22))) 2
                                                      have q123 := Tropic.spot_intro q11 q38 38 (Scale.v ⊥) 31 rfl rfl
                                                      have q124 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q38 39 q35 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 34 q33 31 rfl rfl) _ _ q123 (Tropic.Op.subRow q11 (Scale.v ⊥) q33)
                                                      have q125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q38 _ (@Tropic.Lin.radd q11 q38 _ _ (@Tropic.spot_intro q11 q38 37 _ 31 rfl rfl) _ _
                                                        (Tropic.spot_intro q11 q38 35 2 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 38 _ 31 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _ q124
                                                      have q126 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q121 _ q122) _ q125
                                                      have q129 := fun (q127 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q13 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q11 q22 q13) (Slot.ell_lt s) (@Iff.mpr _ _
                                                        (@Tropic.Op.leSub q11 q13 q22) (@Tropic.Step.sign_cover q11 _ q127))
                                                      have q130 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q11 q38 36 _ 31 rfl rfl) (Classical.byContradiction q129)
                                                      have q131 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 36)) q130 2
                                                      have q132 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q126) _ q131
                                                      have q133 := Tropic.spot_intro q11 q38 37 (Tropic.Op.sub q11 (Scale.v ⊥) 2) 31 rfl rfl
                                                      have q134 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 _ _) Scale.v_bot)
                                                      have q136 := @Iff.mp _ (Tropic.Good q11 false false q35) (Tropic.Op.eqSub q11 (Scale.v ⊥) q33) rfl
                                                      have q137 := Tropic.Lin.ofGood q11 q38 true q22 true q35 (Tropic.Pack.spot (Nat.pow 31 39)) (Tropic.spot_intro q11 q38 39 q35 31 rfl rfl) (Tropic.Step.of_zero _ _ true q136)
                                                      have q141 := fun (q120 : ¬Tropic.Promo q11 true q22 q33) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q38 34 q33 31 rfl rfl) q120 :);
                                                        have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 34))) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 39))) q137 :);
                                                        have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q133 q134) _ q138 :);
                                                        (Tropic.Lin.finish q11 q38 true q22 true (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q11 q38 3 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2)))
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 36)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 31 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.Pack.spot (Nat.pow 31 35)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 39)) (Tropic.Pack.spot (Nat.pow 31 34))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 31 38)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 36)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 39)))))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q139) 1
                                                           (@Tropic.checked q11 q38 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 q69 q22) (@HB.ell_pos _)) :)
                                                      have q142 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141)
                                                      have q145 := fun (q143 : Tropic.Good q11 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q11 true true q22) (Tropic.Op.ltNot q11 q69 q22) (HB.ell_pos (Slot.I s))
                                                        (Tropic.Step.of_zero q11 q22 true q143)
                                                      have q146 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q11 q38 34 q33 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) (@And.left _ _
                                                        (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q51 _ _ q142 q145) (Tropic.Mag.twoMark q11 q113)
                                                      have q148 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q38 _ (@Tropic.Lin.radd q11 q38 _ _ (@Tropic.spot_intro q11 q38 40 _ 31 rfl rfl) q32 _
                                                        (Tropic.spot_intro q11 q38 33 q32 31 rfl rfl) q13 _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) (@Tropic.Op.subRow q11 q13 q32))) 2
                                                      have q149 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q121 _ q148) _ q125
                                                      have q152 := fun (q150 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q13 q32)) => @Iff.mp (q32 < 1) _ (Tropic.Op.ltNot q11 q32 q13) (Slot.ell_lt t) (@Iff.mpr _ _
                                                        (@Tropic.Op.leSub q11 q13 q32) (@Tropic.Step.sign_cover q11 _ q150))
                                                      have q153 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q11 q38 40 _ 31 rfl rfl) (Classical.byContradiction q152)
                                                      have q154 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 40)) q153 2
                                                      have q155 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q149) _ q154
                                                      have q157 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q11 q38 39 q35 31 rfl rfl) (Tropic.Step.of_zero _ _ true q136)
                                                      have q161 := fun (q147 : ¬Tropic.Cmp q11 q51 q32 q33) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q38 34 q33 31 rfl rfl) q147 :);
                                                        have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 34))) q156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 39))) q157 :);
                                                        have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q133 q134) _ q158 :);
                                                        (Tropic.Lin.finish q11 q38 true q32 true (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.spot_intro q11 q38 33 q32 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2)))
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 40)) (Tropic.Pack.spot (Nat.pow 31 33))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 31 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.Pack.spot (Nat.pow 31 35)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 39)) (Tropic.Pack.spot (Nat.pow 31 34))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 31 38)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 40)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 39)))))) (Tropic.Lin.plus _ _ _ _ _ q155 _ q159) 1
                                                           (@Tropic.checked q11 q38 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q69 q32) (HB.ell_pos (Slot.I t))) :)
                                                      have q162 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q38 33 q32 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 34 q33 31 rfl rfl) (Classical.byContradiction q161) q110
                                                        (Tropic.Mag.twoMark q11 q113)
                                                      have q165 := @Iff.mp _ (Tropic.Good q11 true true q31) (Tropic.Op.leSub q11 (Slot.t t) q23) (@And.right _ _ (@And.right _ _ ht))
                                                      have q166 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q11 q38 31 q31 31 rfl rfl) q165
                                                      have q170 := fun (q163 : ¬Tropic.Cmp q11 q51 (Slot.t t) q23) => have q164 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q38 5 q23 31 rfl rfl) q163 :);
                                                        have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))) q166 :);
                                                        have q168 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q38 _ _ _ (@Tropic.Lin.radd q11 q38 q31 _ (@Tropic.spot_intro q11 q38 31 q31 31 rfl rfl) q23 _
                                                        (Tropic.spot_intro q11 q38 5 q23 31 rfl rfl) _ _ q104 (@Tropic.Op.subRow q11 _ q23))) _ q167 :);
                                                        (Tropic.Lin.finish q11 q38 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 31 32)) q104 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31))
                                                           (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 31 31))))) q168 0 (@Tropic.checked q11 q38 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q69 (Slot.t t)) (Slot.t_pos t)) :)
                                                      have q171 := Tropic.Mag.weak _ _ _ _ _ _ q104 _ _ (Tropic.spot_intro q11 q38 5 q23 31 rfl rfl) (Classical.byContradiction q170) q107 (Tropic.Mag.twoMark q11 q113)
                                                      have q172 := Tropic.Mag.plus _ _ _ _ q146 _ (Tropic.Mag.plus _ _ _ _ q162 _ q171)
                                                      have q174 := @Iff.mp _ (¬Tropic.Cmp q11 q23 q25 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                      have q175 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q38 9 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q113 _ q25 q114)
                                                      have q176 := @Iff.mp _ (¬Tropic.Cmp q11 q61 q25 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                      have q177 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q11 q38 8 q25 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 9 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q25)
                                                        (Tropic.Step.cmp_z _ _ _ _ q176) (Tropic.Mag.twoMark q11 q113)
                                                      have q178 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q82) _ (Tropic.Mag.plus _ _ _ _ q175 _ q177)
                                                      have q179 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 8 q25 31 rfl rfl) q174 q63 _ q178
                                                        (@Tropic.checked q11 q38 _ 31 rfl rfl)
                                                      have q180 := @Iff.mp _ (¬Tropic.Cmp q11 q25 q26 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                      have q181 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q113 _ q24 (@Tropic.Mag.leftMark q11 q113 _ q28 (@Tropic.Mag.rootMark q11 q113)))
                                                      have q182 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q38 11 _ 31 rfl rfl) q181
                                                      have q183 := Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.weak q11 q38 q113 q51 q26 _ (Tropic.spot_intro q11 q38 10 q26 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 11 _ 31 rfl rfl)
                                                        (@Tropic.Step.cost_lb q11 q26) (@Tropic.Step.cmp_z q11 q25 q26 q13 q180) (Tropic.Mag.twoMark q11 q113))
                                                      have q184 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q82) _ q183
                                                      have q185 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 10 q26 31 rfl rfl) q180 q63 _ q184
                                                        (@Tropic.checked q11 q38 _ 31 rfl rfl)
                                                      have q187 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q38 12 q27 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                        (Tropic.Step.cmp_z _ _ _ _ q62) (@Tropic.Mag.rightMark q11 q113 _ q24 (@Tropic.Mag.leftMark q11 q113 _ q28 (@Tropic.Mag.rootMark q11 q113)))
                                                      have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 12 q27 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                        (@Params.gaps_d q2))) q63 _ q187 (@Tropic.checked q11 q38 _ 31 rfl rfl)
                                                      have q189 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q38 14 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q113 _ q28 (@Tropic.Mag.rootMark q11 q113))
                                                      have q190 := Tropic.Mag.plus _ _ _ _ q189 _ (@Tropic.Mag.weak q11 q38 q113 q51 q28 _ (Tropic.spot_intro q11 q38 13 q28 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 14 _ 31 rfl rfl)
                                                        (@Tropic.Step.cost_lb q11 q28) (@Tropic.Step.cmp_z q11 q24 q28 q13 q81) (Tropic.Mag.twoMark q11 q113))
                                                      have q191 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q82) _ q190
                                                      have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 13 q28 31 rfl rfl) q81 q63 _ q191
                                                        (@Tropic.checked q11 q38 _ 31 rfl rfl)
                                                      have q194 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q82) _ (@Tropic.Mag.plus q11 q38 q113 _ (@Tropic.Mag.marked q11 q38 q113 q12 _ q87
                                                        (@Tropic.Mag.leftMark q11 q113 q12 q23 (Tropic.Mag.leftMark _ _ _ _ q114))) _ (@Tropic.Mag.weak q11 q38 q113 q51 q12 _ (Tropic.spot_intro q11 q38 15 q12 31 rfl rfl) _ _ q87
                                                        (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q11 q113)))
                                                      have q195 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 15 q12 31 rfl rfl) q86 q63 _ q194
                                                        (@Tropic.checked q11 q38 _ 31 rfl rfl)
                                                      have q197 := fun (q102 : ¬Tropic.Cmp q11 q12 (Slot.t t * Slot.ell t) q13) => have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ q103 q102 q63 _ (Tropic.Mag.plus _ _ _ _ q119 _ q172) (@Tropic.checked q11 q38 _ 31 rfl rfl) :);
                                                        have q186 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q173 q179) q185 :); have q193 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q188) q192 :);
                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q193 q195) :)
                                                      have q198 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 (Slot.mu t)) (Classical.byContradiction q197)
                                                      have q199 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q30) (@Iff.refl _) q198
                                                      have q217 := Tropic.spot_intro q11 q38 2 (Slot.t s) 31 rfl rfl
                                                      have q218 := Tropic.spot_intro q11 q38 1 (Slot.t s * Slot.ell s) 31 rfl rfl
                                                      have q221 := fun (q219 : Tropic.Good q11 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q11 true true (Slot.t s)) (Tropic.Op.ltNot q11 q69 (Slot.t s)) (Slot.t_pos s)
                                                        (Tropic.Step.of_zero q11 (Slot.t s) true q219)
                                                      have q222 := Tropic.Step.prod_nz q11 (Slot.t s) q22 (Slot.t s * Slot.ell s) rfl q221 q145
                                                      have q223 := Tropic.Mag.ofMul _ _ _ _ q217 _ _ (Tropic.spot_intro q11 q38 3 q22 31 rfl rfl) _ _ q218 rfl q222
                                                      have q224 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q82) _ (Tropic.Mag.ofUnit _ _ q113 _ q223)
                                                      have q225 := Tropic.Mag.plus _ _ _ _ q224 _ (Tropic.Mag.plus _ _ _ _ q116 _ q118)
                                                      have q226 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q38 6 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q113 _ q24 (@Tropic.Mag.leftMark q11 q113 _ q28
                                                        (@Tropic.Mag.rootMark q11 q113)))
                                                      have q228 := Tropic.Lin.rzPlus _ _ _ q121 _ (@Tropic.Lin.rzPlus q11 q38 _ q122 _ (@Tropic.Lin.radd q11 q38 q36 _ (@Tropic.spot_intro q11 q38 41 q36 31 rfl rfl) q24 _
                                                        (Tropic.spot_intro q11 q38 7 q24 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 35 2 31 rfl rfl) (@Tropic.Op.subRow q11 _ q24)))
                                                      have q229 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q228) _ q131
                                                      have q231 := @Iff.mp _ (Tropic.Good q11 true true q36) (Tropic.Op.leSub q11 2 q24) (@Scale.two_le _)
                                                      have q232 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q11 q38 41 q36 31 rfl rfl) q231
                                                      have q235 := fun (q227 : ¬Tropic.Promo q11 true q22 q24) => have q230 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q38 7 q24 31 rfl rfl) q227 :);
                                                        have q233 := (Tropic.Lin.plus q11 q38 true q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q230 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 41))) q232 :);
                                                        (Tropic.Lin.finish q11 q38 true q22 true (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q11 q38 3 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2))) (Tropic.Pack.plus
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 36)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 31 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 41)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 31 35)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 36)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 31 41))))) (Tropic.Lin.plus _ _ _ _ _ q229 _ q233) 1 (@Tropic.checked q11 q38 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q69 q22) (HB.ell_pos
                                                        (Slot.I s))) :)
                                                      have q236 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q235)
                                                      have q237 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q11 q38 7 q24 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q38 6 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q24)
                                                        (Tropic.Step.cmp_link _ q51 _ _ q236 q145) (Tropic.Mag.twoMark q11 q113)
                                                      have q238 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q11 q38 3 q22 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 7 q24 31 rfl rfl) q236 q145 (Tropic.Mag.twoMark q11 q113)
                                                      have q241 := @Iff.mp _ (Tropic.Good q11 true true q37) (Tropic.Op.leSub q11 (Slot.t s) q23) (@And.right _ _ (@And.right _ _ hs))
                                                      have q242 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q11 q38 42 q37 31 rfl rfl) q241
                                                      have q246 := fun (q239 : ¬Tropic.Cmp q11 q51 (Slot.t s) q23) => have q240 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q38 5 q23 31 rfl rfl) q239 :);
                                                        have q243 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q240 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 42))) q242 :);
                                                        have q244 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q38 _ _ _ (@Tropic.Lin.radd q11 q38 q37 _ (@Tropic.spot_intro q11 q38 42 q37 31 rfl rfl) q23 _
                                                        (Tropic.spot_intro q11 q38 5 q23 31 rfl rfl) _ _ q217 (@Tropic.Op.subRow q11 _ q23))) _ q243 :);
                                                        (Tropic.Lin.finish q11 q38 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 31 2)) q217 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 42))
                                                           (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 31 42))))) q244 0 (@Tropic.checked q11 q38 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q69 (Slot.t s)) (Slot.t_pos s)) :)
                                                      have q247 := Tropic.Mag.weak _ _ _ _ _ _ q217 _ _ (Tropic.spot_intro q11 q38 5 q23 31 rfl rfl) (Classical.byContradiction q246) q221 (Tropic.Mag.twoMark q11 q113)
                                                      have q248 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q226 _ q237) _ (Tropic.Mag.plus _ _ _ _ q238 _ q247)
                                                      have q253 := fun (q1 : ¬q5 ≤ q8) => have q50 := (fun (q47 : Tropic.Good q11 false false q21) => have q49 := (@Iff.mpr (q18 ≤ q48) (Tropic.Good q11 true true q21)
                                                        (Tropic.Op.leSub q11 q18 q20) (Tropic.Step.of_zero _ _ true q47) :); (q1 (Iff.mpr (@RTrop.le q4 q5 q8) q49) :) :); have q57 := (fun (q54 : q18 = q48) => have q55 := (@Iff.mp
                                                        (q18 = q48) (Tropic.Good q11 false false q21) (Tropic.Op.eqSub q11 q18 q20) q54 :); have q56 := (@Iff.mpr (q18 ≤ q48) (Tropic.Good q11 true true q21) (Tropic.Op.leSub q11 q18 q20)
                                                        (Tropic.Step.of_zero _ _ true q55) :); (q1 (Iff.mpr (@RTrop.le q4 q5 q8) q56) :) :); have q58 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q5 q8) (Iff.mpr (@Iff.refl _) q57) :);
                                                        have q60 := (fun (q53 : ¬Tropic.Cmp q11 q12 q13 q21) => @Iff.mp _ (¬¬Grow q12 1 (q18 - q48)) (@Iff.refl _) q58 (@Iff.mpr _ _ (@Iff.refl _) q53) :);
                                                        have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 18 q21 31 rfl rfl) (Classical.byContradiction q60) q63
                                                        (Tropic.Mag.rootMark q11 q12) :); have q67 := (fun (q46 : Tropic.Promo q11 true q21 (max (x - (Slot.mu s + Slot.mu t)) 0)) => have q52 := (Tropic.Step.cmp_link _ q51 _ _
                                                        (@Tropic.Step.promo_cmp q11 q21 _ _ q46) q50 :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.weak q11 q38 q12 q51 q21 _ (Tropic.spot_intro q11 q38 18 q21 31 rfl rfl) _ _
                                                        (@Tropic.spot_intro q11 q38 28 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q11 q21 _ _ q46) q50 (@Tropic.Mag.twoMark q11 q12)) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (@Tropic.spot_intro q11 q38 28 _ 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q52 _ q65 (@Tropic.checked q11 q38 _ 31 rfl rfl) :);
                                                        (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q11 q38 28 _ 31 rfl rfl) q67 :); have q72 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) q68 (Tropic.Pack.spot (Nat.pow 31 27)) q71 :); have q98 := (fun (q73 : Tropic.Promo q11 false q21 q29) =>
                                                        have q96 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q73) q50 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q38 29 q29 31 rfl rfl) _ _
                                                        (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) q95 q96 _ (@Tropic.Mag.plus q11 q38 q12 _ q64 _ (@Tropic.Mag.weak q11 q38 q12 q51 q21 _ (Tropic.spot_intro q11 q38 18 q21 31 rfl rfl) q29 _
                                                        (Tropic.spot_intro q11 q38 29 q29 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q73) q50 (@Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q38 _ 31 rfl rfl) :);
                                                        (Tropic.Mag.finish _ _ q97 :) :); have q99 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q38 29 q29 31 rfl rfl) q98 :); have q202 := (fun
                                                        (q101 : Tropic.Promo q11 true q21 q30) => have q200 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q101) q50 :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q11 q38 30 q30 31 rfl rfl) _ _ (Tropic.spot_intro q11 q38 0 q13 31 rfl rfl) q199 q200 _ (@Tropic.Mag.plus q11 q38 q12 _ q64 _ (@Tropic.Mag.weak q11 q38 q12 q51 q21 _
                                                        (Tropic.spot_intro q11 q38 18 q21 31 rfl rfl) q30 _ (Tropic.spot_intro q11 q38 30 q30 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q101) q50 (@Tropic.Mag.twoMark q11 q12)))
                                                        (@Tropic.checked q11 q38 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q201 :) :); have q203 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q38 30 q30 31 rfl rfl) q202 :);
                                                        have q209 := (fun (q207 : Tropic.Good q11 true true q21) => q1 (@Iff.mpr _ _ (@RTrop.le q4 q5 q8) (@Iff.mpr _ _ (Tropic.Op.leSub q11 q18 q20) q207)) :); have q211 := (fun
                                                        (q17 : ¬Tropic.Promo q11 true q21 q16) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q38 17 q16 31 rfl rfl) q17 :); have q204 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                        (Nat.pow 31 29)) q99 _ q204 :); have q206 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q45 _ q72) _ q205 :); (Tropic.Lin.finish q11 q38 true q21 true (Tropic.Pack.spot
                                                        (Nat.pow 31 18)) (@Tropic.spot_intro q11 _ 18 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))))) (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28)))))
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.spot (Nat.pow 31 27)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30)))))) q206 0 (@Tropic.checked q11 q38 _ 31 rfl rfl) q209 :) :);
                                                        have q212 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q211) :); have q214 := (fun (q14 : ¬Tropic.Cmp q11 q12 q13 q16) => have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (@Tropic.spot_intro q11 _ 17 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 0 q13 31 rfl rfl) q14 (Tropic.Step.cmp_link _ q51 _ _ q212 q50) _ (@Tropic.Mag.plus q11 q38 q12 _ q64 _
                                                        (@Tropic.Mag.weak q11 q38 q12 q51 q21 _ (Tropic.spot_intro q11 q38 18 q21 31 rfl rfl) q16 _ (Tropic.spot_intro q11 q38 17 q16 31 rfl rfl) q212 q50 (@Tropic.Mag.twoMark q11 q12)))
                                                        (@Tropic.checked q11 q38 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q213 :) :); have q216 := (fun (q9 : Tropic.Cmp q11 q12 (Slot.t s * Slot.ell s) q13) => @Iff.mp _
                                                        (¬Tropic.Cmp q11 q12 q13 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) q9) (Classical.byContradiction q214) :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 31 rfl rfl) q216 q63 _ (Tropic.Mag.plus _ _ _ _ q225 _ q248) (@Tropic.checked q11 q38 _ 31 rfl rfl) :);
                                                        have q250 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q249 q179) q185 :); have q251 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q250 q188) q192 :);
                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q251 q195) :)
                                                      exact Classical.byContradiction q253))) z.unit_nonneg

theorem ev_pair_surj {s t x} (hs : z.Live s) (ht : z.Live t)
    (hx : z.Width x) (apart : s.Apart t)
    (h : s.mu + t.mu ≤ₐ[z.G.v] x) :
    ((z.ev s x).pair (z.ev t x)).Surjective := by
  rw [Hom.surjective_iff_dim_le_rank, z.ev_pair_dim_mass hs ht hx apart,
    HX.Obj.dim_prod, z.dim_X_mass hs, z.dim_X_mass ht]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (le_min (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toSettings
                                               let q3 := q2.G
                                               let q4 := Scale.res q3 (Slot.mu s)
                                               let q5 := Scale.res q3 (Slot.mu t)
                                               let q6 := q4 + q5
                                               let q7 := Scale.res q3 x
                                               have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                               let q11 := Scale.v q3
                                               let q12 := Slot.t s * Slot.ell s
                                               let q13 := Tropic.Step.one q10
                                               let q15 := Scale.R.val q4
                                               let q16 := Slot.mu s - q15
                                               let q18 := Scale.R.val q5
                                               let q19 := q15 + q18
                                               let q20 := Scale.R.val q7
                                               let q21 := Tropic.Op.sub q10 q19 q20
                                               let q22 := Slot.t t * Slot.ell t
                                               let q23 := Slot.mu s + Slot.mu t - x
                                               let q24 := Slot.mu t - q18
                                               let q25 := x - q20
                                               let q26 := q2.bar
                                               let q27 := Scale.v q2.h
                                               let q28 : (Tropic.Basis q10) := { base := 31, env := Tropic.fork q10 9 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q12) (Tropic.fork q10 2 (fun h => q15)
                                                                                   (Tropic.fork q10 3 (fun h => q16) fun h => q21))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => q18) fun h => q19) (Tropic.fork q10 7 (fun h => q20)
                                                                                   (Tropic.fork q10 8 (fun h => q22) fun h => Slot.mu s + Slot.mu t)))) (Tropic.fork q10 14 (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => q23) fun h => x)
                                                 (Tropic.fork q10 12 (fun h => Tropic.Op.sub q10 (max q23 0) q23) (Tropic.fork q10 13 (fun h => max q23 0) fun h => q24))) (Tropic.fork q10 17 (Tropic.fork q10 15 (fun h => q25)
                                                 (Tropic.fork q10 16 (fun h => q26) fun h => q27)) (Tropic.fork q10 18 (fun h => Tropic.Step.cost q10 q27) (Tropic.fork q10 19 (fun h => q11) fun h => Tropic.Step.cost q10 q11)))) }
                                               have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q28 2 q15 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 5 q18 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 6 q19 31 rfl rfl) (@Eq.refl
                                                 (Hy ℝ) q19)
                                               have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q28 4 q21 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 7 q20 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 6 q19 31 rfl rfl)
                                                 (Tropic.Op.subRow q10 q19 q20)
                                               have q31 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q30)
                                               have q32 := Tropic.spot_intro q10 q28 9 (Slot.mu s + Slot.mu t) 31 rfl rfl
                                               have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q28 10 q23 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 11 x 31 rfl rfl) _ _ q32 (Tropic.Op.subRow q10 (Slot.mu s + Slot.mu t) x)
                                               have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q28 _ (@Tropic.Lin.radd q10 q28 q12 _ (@Tropic.spot_intro q10 q28 1 q12 31 rfl rfl) q22 _
                                                 (@Tropic.spot_intro q10 q28 8 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 9 _ 31 rfl rfl) rfl)) _ q33
                                               have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q28 _ (@Tropic.Lin.radd q10 q28 _ _ (@Tropic.spot_intro q10 q28 12 _ 31 rfl rfl) q23 _
                                                 (Tropic.spot_intro q10 q28 10 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 13 _ 31 rfl rfl) (@Tropic.Op.subRow q10 _ q23))) _ (@Tropic.Lin.rzNeg q10 q28 _ (@Tropic.Lin.radd q10 q28 q16 _
                                                 (@Tropic.spot_intro q10 q28 3 q16 31 rfl rfl) q15 _ (Tropic.spot_intro q10 q28 2 q15 31 rfl rfl) q12 _ (@Tropic.spot_intro q10 q28 1 q12 31 rfl rfl) (@Tropic.Op.subRow q10 q12 q15)))
                                               have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q28 15 q25 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 7 q20 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 11 x 31 rfl rfl)
                                                 (Tropic.Op.subRow q10 x q20)
                                               have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q28 _ (@Tropic.Lin.radd q10 q28 q24 _ (@Tropic.spot_intro q10 q28 14 q24 31 rfl rfl) q18 _
                                                 (Tropic.spot_intro q10 q28 5 q18 31 rfl rfl) q22 _ (@Tropic.spot_intro q10 q28 8 q22 31 rfl rfl) (@Tropic.Op.subRow q10 q22 q18))) _ q36
                                               have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
                                               let q41 := Scale.R.val q6
                                               let q44 := Tropic.Step.two q10
                                               have q54 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q26 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                               let q55 := Scale.v q2.r
                                               have q56 := Tropic.Step.cmp_link q10 q55 q26 q13 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q54)
                                               let q62 := Tropic.Step.zero q10
                                               have q63 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q10 q28 12 _ 31 rfl rfl) (Tropic.Op.maxX q10 q23 q62)
                                               have q86 := fun (q84 : Tropic.Good q10 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q10 true true (Slot.t t)) (Tropic.Op.ltNot q10 q62 (Slot.t t)) (Slot.t_pos t)
                                                 (Tropic.Step.of_zero q10 (Slot.t t) true q84)
                                               let q88 := HB.ell (Slot.I t)
                                               have q90 := fun (q87 : Tropic.Good q10 false false q88) => @Iff.mp (0 < q88) (¬Tropic.Good q10 true true q88) (Tropic.Op.ltNot q10 q62 q88) (HB.ell_pos (Slot.I t))
                                                 (Tropic.Step.of_zero q10 q88 true q87)
                                               have q93 := fun (q91 : ¬Tropic.Good q10 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q10 true true (Slot.t t)) (Tropic.Op.ltNot q10 q62 (Slot.t t)) (Slot.t_pos t)
                                                 (Tropic.Step.sign_cover _ _ q91)
                                               have q96 := fun (q94 : ¬Tropic.Good q10 true false q88) => @Iff.mp (0 < q88) (¬Tropic.Good q10 true true q88) (Tropic.Op.ltNot q10 q62 q88) (HB.ell_pos (Slot.I t))
                                                 (Tropic.Step.sign_cover _ _ q94)
                                               have q97 := Tropic.Step.prod_sign q10 (Slot.t t) q88 q22 rfl false false (Classical.byContradiction q93) (Classical.byContradiction q96)
                                               have q99 := fun (q83 : Tropic.Good q10 true true q22) => Tropic.Step.prod_nz q10 (Slot.t t) q88 q22 rfl q86 q90 (Tropic.Step.sign_zero _ _ q97 q83)
                                               have q103 := Tropic.Step.prod_nz q10 (Slot.t t) q88 q22 rfl q86 q90
                                               let q111 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (Params.d z.toParams)) q55) q27) q11
                                               have q112 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q111)
                                               have q113 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q112)
                                               have q114 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 16 q26 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                 (Tropic.Step.cmp_z _ _ _ _ q54) q113
                                               have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 16 q26 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@Params.gaps_d _))) q56 _ q114 (@Tropic.checked q10 q28 _ 31 rfl rfl)
                                               have q116 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                               have q117 := @Iff.mp _ (¬Tropic.Cmp q10 q55 q27 q13) (@Iff.refl _) (And.left (And.right q116))
                                               have q118 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl)
                                               have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q111 _ q118) _ (@Tropic.Mag.plus q10 q28 q111 _ (@Tropic.Mag.marked q10 q28 q111 q27 _ (@Tropic.spot_intro q10 q28 18 _ 31 rfl rfl)
                                                 (@Tropic.Mag.rightMark q10 q111 _ q27 q112)) _ (@Tropic.Mag.weak q10 q28 q111 q44 q27 _ (Tropic.spot_intro q10 q28 17 q27 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 18 _ 31 rfl rfl)
                                                 (@Tropic.Step.cost_lb q10 q27) (@Tropic.Step.cmp_z q10 q55 q27 q13 q117) (@Tropic.Mag.twoMark q10 q111)))
                                               have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 17 q27 31 rfl rfl) q117 q56 _ q119
                                                 (@Tropic.checked q10 q28 _ 31 rfl rfl)
                                               have q121 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q28 20 _ 31 rfl rfl) (@Tropic.Mag.rightMark q10 q111 _ q11 (Tropic.Mag.rootMark q10 q111))
                                               have q122 := @Iff.mp _ (¬Tropic.Cmp q10 q27 q11 q13) (@Iff.refl _) (@And.right _ _ (And.right q116))
                                               have q123 := Tropic.spot_intro q10 q28 20 (Tropic.Step.cost q10 q11) 31 rfl rfl
                                               have q124 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q10 q28 19 q11 31 rfl rfl) _ _ q123 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q122) (Tropic.Mag.twoMark q10 q111)
                                               have q125 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q111 _ q118) _ (Tropic.Mag.plus _ _ _ _ q121 _ q124)
                                               have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 19 q11 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (And.right q116))) q56 _ q125 (@Tropic.checked q10 q28 _ 31 rfl rfl)
                                               have q127 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q115 q120) q126
                                               have q129 := fun (q110 : ¬Tropic.Cmp q10 q11 x q13) => have q128 := (Tropic.Mag.joinOut _ _ _ _ q127 (@Tropic.Mag.forceOut q10 q28 q111 q11 q13 _
                                                 (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) x _ (Tropic.spot_intro q10 q28 11 x 31 rfl rfl) q110 q56 _ (@Tropic.Mag.weak q10 q28 q111 _ x _ (Tropic.spot_intro q10 q28 11 x 31 rfl rfl) q13 _
                                                 (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) (@And.right _ _ hx) (@Tropic.Step.cmp_z q10 q11 x q13 q110) (@Tropic.Mag.leftMark q10 q111 _ q55 (Tropic.Mag.leftMark _ _ _ _ q112)))
                                                 (@Tropic.checked q10 q28 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q128 :)
                                               have q130 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q129)
                                               have q131 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q13 q25) (@Iff.refl _) q130
                                               have q160 := fun (q158 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q62 (Slot.t s)) (Slot.t_pos s)
                                                 (Tropic.Step.of_zero q10 (Slot.t s) true q158)
                                               let q162 := HB.ell (Slot.I s)
                                               have q164 := fun (q161 : Tropic.Good q10 false false q162) => @Iff.mp (0 < q162) (¬Tropic.Good q10 true true q162) (Tropic.Op.ltNot q10 q62 q162) (HB.ell_pos (Slot.I s))
                                                 (Tropic.Step.of_zero q10 q162 true q161)
                                               have q167 := fun (q165 : ¬Tropic.Good q10 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q62 (Slot.t s)) (Slot.t_pos s)
                                                 (Tropic.Step.sign_cover _ _ q165)
                                               have q170 := fun (q168 : ¬Tropic.Good q10 true false q162) => @Iff.mp (0 < q162) (¬Tropic.Good q10 true true q162) (Tropic.Op.ltNot q10 q62 q162) (HB.ell_pos (Slot.I s))
                                                 (Tropic.Step.sign_cover _ _ q168)
                                               have q171 := Tropic.Step.prod_sign q10 (Slot.t s) q162 q12 rfl false false (Classical.byContradiction q167) (Classical.byContradiction q170)
                                               have q173 := fun (q157 : Tropic.Good q10 true true q12) => Tropic.Step.prod_nz q10 (Slot.t s) q162 q12 rfl q160 q164 (Tropic.Step.sign_zero _ _ q171 q157)
                                               have q177 := Tropic.Step.prod_nz q10 (Slot.t s) q162 q12 rfl q160 q164
                                               have q181 := fun (q1 : ¬q6 ≤ q7) => have q43 := (fun (q40 : Tropic.Good q10 false false q21) => have q42 := (@Iff.mpr (q41 ≤ q20) (Tropic.Good q10 true true q21) (Tropic.Op.leSub q10 q19 q20)
                                                 (Tropic.Step.of_zero _ _ true q40) :); (q1 (Iff.mpr (@RTrop.le q3 q6 q7) q42) :) :); have q50 := (fun (q47 : q41 = q20) => have q48 := (@Iff.mp (q41 = q20) (Tropic.Good q10 false false q21)
                                                 (Tropic.Op.eqSub q10 q19 q20) q47 :); have q49 := (@Iff.mpr (q41 ≤ q20) (Tropic.Good q10 true true q21) (Tropic.Op.leSub q10 q19 q20) (Tropic.Step.of_zero _ _ true q48) :); (q1 (Iff.mpr
                                                 (@RTrop.le q3 q6 q7) q49) :) :); have q51 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q6 q7) (Iff.mpr (@Iff.refl _) q50) :); have q53 := (fun (q46 : ¬Tropic.Cmp q10 q11 q13 q21) => @Iff.mp _
                                                 (¬¬Grow q11 1 (q41 - q20)) (@Iff.refl _) q51 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q28 4 q21 31 rfl rfl) (Classical.byContradiction q53) q56 (Tropic.Mag.rootMark q10 q11) :); have q60 := (fun (q39 : Tropic.Promo q10 true q21 (max q23 0)) =>
                                                 have q45 := (Tropic.Step.cmp_link _ q44 _ _ (@Tropic.Step.promo_cmp q10 q21 _ _ q39) q43 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q10 q28 q11 q44 q21 _
                                                 (Tropic.spot_intro q10 q28 4 q21 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 13 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q10 q21 _ _ q39) q43 (@Tropic.Mag.twoMark q10 q11)) :);
                                                 have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q28 13 _ 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q45 _ q58
                                                 (@Tropic.checked q10 q28 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q28 13 _ 31 rfl rfl) q60 :);
                                                 have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q61 (Tropic.Pack.spot (Nat.pow 31 12)) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ _
                                                 (Tropic.Lin.ofZero _ _ true q21 _ q38) _ q64 :); have q107 := (fun (q67 : Tropic.Promo q10 false q21 q24) => have q70 := (Tropic.Step.cmp_link _ q44 _ _
                                                 (Tropic.Step.promo_cmp _ _ _ _ q67) q43 :); have q72 := (fun (q69 : ¬Tropic.Cmp q10 q11 q13 q24) => have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q28 14 q24 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) q69 q70 _ (@Tropic.Mag.plus q10 q28 q11 _ q57 _ (@Tropic.Mag.weak q10 q28 q11 q44 q21 _
                                                 (Tropic.spot_intro q10 q28 4 q21 31 rfl rfl) q24 _ (Tropic.spot_intro q10 q28 14 q24 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q67) q43 (@Tropic.Mag.twoMark q10 q11)))
                                                 (@Tropic.checked q10 q28 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q74 := (fun (q68 : Tropic.Cmp q10 q11 q22 q13) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q13 q24) (@Iff.refl _)
                                                 (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 _) q68) (Classical.byContradiction q72) :); have q78 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q67) :); have q79 := (fun
                                                 (q77 : Tropic.Promo q10 true q22 q24) => Tropic.Step.promo_sign _ _ _ _ q77 q78 :); have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 14 q24 31 rfl rfl) q79 :);
                                                 have q101 := (fun (q75 : ¬Tropic.Promo q10 true q22 q18) => have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 5 q18 31 rfl rfl) q75 :);
                                                 have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q80 :);
                                                 have q82 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q28 _ q22 _ (@Tropic.Lin.radd q10 q28 q24 _ (Tropic.spot_intro q10 q28 14 q24 31 rfl rfl) q18 _
                                                 (Tropic.spot_intro q10 q28 5 q18 31 rfl rfl) q22 _ (Tropic.spot_intro q10 q28 8 q22 31 rfl rfl) (@Tropic.Op.subRow q10 q22 q18))) _ q81 :); (Tropic.Lin.finish q10 q28 true q22 true
                                                 (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q10 q28 8 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot
                                                 (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 31 14))))) q82 0 (@Tropic.checked q10 q28 _ 31 rfl rfl) q99 :) :); have q102 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101) :);
                                                 have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 5 q18 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) (@Scale.R.mod q3 q5)
                                                 (Tropic.Step.cmp_link _ q44 _ _ q102 q103) (Tropic.Mag.rootMark q10 q11) :); have q105 := (Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q10 q28 8 q22 31 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q28 5 q18 31 rfl rfl) q102 q103 (Tropic.Mag.twoMark q10 q11) :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q28 8 q22 31 rfl rfl) q74 q56 _ (Tropic.Mag.plus _ _ _ _ q104 _ q105) (@Tropic.checked q10 q28 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :) :);
                                                 have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 14 q24 31 rfl rfl) q107 :); have q134 := (fun (q109 : Tropic.Promo q10 true q21 q25) =>
                                                 have q132 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q109) q43 :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 15 q25 31 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) q131 q132 _ (@Tropic.Mag.plus q10 q28 q11 _ q57 _ (@Tropic.Mag.weak q10 q28 q11 q44 q21 _ (Tropic.spot_intro q10 q28 4 q21 31 rfl rfl) q25 _
                                                 (Tropic.spot_intro q10 q28 15 q25 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q109) q43 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q28 _ 31 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q133 :) :); have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 15 q25 31 rfl rfl) q134 :); have q136 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.spot (Nat.pow 31 14)) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q135 :); have q140 := (fun (q138 : Tropic.Good q10 true true q21) => q1 (@Iff.mpr _ _
                                                 (@RTrop.le q3 q6 q7) (@Iff.mpr _ _ (Tropic.Op.leSub q10 q19 q20) q138)) :); have q142 := (fun (q17 : ¬Tropic.Promo q10 false q21 q16) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q28 3 q16 31 rfl rfl) q17 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 3)) q66 _ q136 :); (Tropic.Lin.finish q10 q28 true q21 true
                                                 (Tropic.Pack.spot (Nat.pow 31 4)) (@Tropic.spot_intro q10 _ 4 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))))
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))))
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q137) 0 (@Tropic.checked q10 q28 _ 31 rfl rfl) q140 :) :);
                                                 have q143 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q142) :); have q145 := (fun (q14 : ¬Tropic.Cmp q10 q11 q13 q16) => have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (@Tropic.spot_intro q10 _ 3 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 0 q13 31 rfl rfl) q14 (Tropic.Step.cmp_link _ q44 _ _ q143 q43) _ (@Tropic.Mag.plus q10 q28 q11 _ q57 _
                                                 (@Tropic.Mag.weak q10 q28 q11 q44 q21 _ (Tropic.spot_intro q10 q28 4 q21 31 rfl rfl) q16 _ (Tropic.spot_intro q10 q28 3 q16 31 rfl rfl) q143 q43 (Tropic.Mag.twoMark q10 q11)))
                                                 (@Tropic.checked q10 q28 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q144 :) :); have q147 := (fun (q8 : Tropic.Cmp q10 q11 q12 q13) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q13 q16) (@Iff.refl _)
                                                 (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 _) q8) (Classical.byContradiction q145) :); have q151 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q142) :); have q153 := (fun
                                                 (q150 : Tropic.Promo q10 true q12 q16) => Tropic.Step.promo_sign _ _ _ _ q150 (Tropic.Step.sign_cover _ _ q151) :); have q154 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q28 3 q16 31 rfl rfl) q153 :); have q175 := (fun (q148 : ¬Tropic.Promo q10 true q12 q15) => have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q10 q28 2 q15 31 rfl rfl) q148 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q149 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 31 3))) q154 :); have q156 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q28 _ q12 _ (@Tropic.Lin.radd q10 q28 q16 _ (Tropic.spot_intro q10 q28 3 q16 31 rfl rfl) q15 _
                                                 (Tropic.spot_intro q10 q28 2 q15 31 rfl rfl) q12 _ (Tropic.spot_intro q10 q28 1 q12 31 rfl rfl) (@Tropic.Op.subRow q10 q12 q15))) _ q155 :); (Tropic.Lin.finish q10 q28 true q12 true
                                                 (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q10 q28 1 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                 (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 31 3))))) q156 0 (@Tropic.checked q10 q28 _ 31 rfl rfl) q173 :) :); have q176 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175) :);
                                                 have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 2 q15 31 rfl rfl) _ _ (Tropic.spot_intro q10 q28 0 q13 31 rfl rfl) (@Scale.R.mod q3 q4)
                                                 (Tropic.Step.cmp_link _ q44 _ _ q176 q177) (Tropic.Mag.rootMark q10 q11) :); have q179 := (Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q10 q28 1 q12 31 rfl rfl) _ _
                                                 (Tropic.spot_intro q10 q28 2 q15 31 rfl rfl) q176 q177 (Tropic.Mag.twoMark q10 q11) :); have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) _ _
                                                 (@Tropic.spot_intro _ _ 1 _ 31 rfl rfl) q147 q56 _ (Tropic.Mag.plus _ _ _ _ q178 _ q179) (@Tropic.checked q10 q28 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q180 :)
                                               exact Classical.byContradiction q181)) le_rfl) z.unit_nonneg

set_option maxHeartbeats 4000000 in
theorem ev_inj {s x} (hs : z.Live s) (hx : z.Width x) (h : x ≤ₐ[z.G.v] s.mu) :
    (z.ev s x).Injective := by
  rcases le_total x s.mu with g|g
  · exact z.ev_inj_small hs hx (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toSettings
                                    let q3 := Scale.v q2.sharp
                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                    let q7 := Tropic.Step.two q6
                                    let q8 := x - Slot.mu s
                                    let q9 := max q8 0
                                    let q10 := Tropic.Op.sub q6 q9 q8
                                    let q13 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9
                                      (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                    have q14 := Tropic.spot_intro q6 q13 3 (Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) 7 rfl rfl
                                    have q15 := Tropic.spot_intro q6 q13 4 (Tropic.Step.zero q6) 7 rfl rfl
                                    have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) (Tropic.Op.subRow q6 q9 (Tropic.Step.zero q6))
                                    have q17 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                    have q18 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                    have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 (Tropic.Step.of_zero _ _ false q18)
                                    have q20 := Tropic.Lin.ofGood _ _ true q9 false _ _ q14 (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                                    have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) q19 (Tropic.Pack.spot (Nat.pow 7 3)) q20
                                    have q23 := fun (q12 : ¬Tropic.Good q6 true false q9) => Tropic.Lin.finish q6 q13 true q9 false (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) q12
                                    have q25 := fun (q11 : Tropic.Promo q6 false q8 q9) => Tropic.Step.promo_sign _ _ _ _ q11 (Classical.byContradiction q23)
                                    have q26 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) q25
                                    let q35 := Tropic.Step.one q6
                                    let q37 := q2.bar
                                    have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q37 q35) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                    have q39 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q37 q35 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                    have q42 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 (Tropic.Step.of_zero _ _ true q18)
                                    have q67 := fun (q1 : ¬AlmostLE q3 x (Slot.mu s)) => have q36 := (fun (q34 : ¬Tropic.Cmp q6 q3 q35 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q36) q39 :); have q50 := (fun (q47 : Tropic.Good q6 true true q9) => have q48 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q23) q47 :);
                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 q48 :) :); have q52 := (fun (q41 : ¬Tropic.Good q6 false false q10) => have q43 := (Tropic.Op.maxComp q6 q8
                                      (Tropic.Step.zero q6) q41 :); have q44 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) true q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 4))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q14 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q6 q13 _ q9 _ q16) _ q45 :); (Tropic.Lin.finish q6 q13 true q9 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q46 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) q50 :) :); have q54 := (fun (q33 : Tropic.Cmp q6 q7 q9 q10) =>
                                      Tropic.Step.cmp_link _ _ _ _ q33 q40 (Classical.byContradiction q52) :); have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q54 :); have q59 := (fun
                                      (q31 : ¬Tropic.Cmp q6 q7 q9 q8) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 1 q8 7 rfl rfl) q31 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 7 1))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q9 _ (@Tropic.Lin.radd q6 q13 q10 _
                                      (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q8 _ (@Tropic.spot_intro q6 q13 1 q8 7 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) (@Tropic.Op.subRow q6 q9 q8))) _ q56 :);
                                      (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) _ q57 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) q40 :) :); have q62 := (fun (q30 : Tropic.Good q6 true false q8) =>
                                      have q60 := (Tropic.Step.sign_zero _ _ q30 (@Iff.mp _ _ (@Tropic.Op.leSub q6 x _) g) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q40 q60 :) :); have q64 := (fun
                                      (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q4 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                      (Nat.pow 7 2)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q8 _ (@Tropic.Lin.radd q6 _ q10 _
                                      (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 1 q8 7 rfl rfl) q9 _ (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) (@Tropic.Op.subRow q6 q9 q8))) _ q28 :);
                                      (Tropic.Lin.finish q6 q13 true q8 false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                      (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q29 0
                                      (@Tropic.checked q6 q13 _ 7 rfl rfl) q62 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q40 :);
                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 (Classical.byContradiction q52) :)
                                    exact Classical.byContradiction q67))
  refine ((z.ev_surj_large hs hx (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := z.toSettings
                                      let q3 := Scale.v q2.sharp
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Slot.mu s - x
                                      let q7 := max q6 0
                                      let q8 := Tropic.Op.sub q5 q7 q6
                                      let q9 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q7
                                        (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5)) }
                                      have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q7 11 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
                                      have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 4 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q9 2 q7 11 rfl rfl)
                                        (@Tropic.Op.subRow q5 q7 _))
                                      have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                      have q13 := Tropic.spot_intro q5 q9 4 (Tropic.Step.zero q5) 11 rfl rfl
                                      have q14 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                      have q15 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q13 (Tropic.Step.of_zero _ _ false q14)
                                      have q16 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 11 4)) q15
                                      let q23 := Tropic.Step.one q5
                                      let q25 := q2.bar
                                      have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q25 q23) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                      have q27 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q25 q23 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q26)
                                      have q33 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q9 3 _ 11 rfl rfl) (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5))
                                      let q37 := Tropic.Step.two q5
                                      have q51 := fun (q1 : ¬AlmostLE q3 (Slot.mu s) x) => have q24 := (fun (q22 : ¬Tropic.Cmp q5 q3 q23 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q24) q27 :); have q30 := (fun (q17 : ¬Tropic.Good q5 false false q8) => have q18 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q17 :);
                                        have q19 := (Tropic.Lin.ofGood _ _ false q7 true _ _ (@Tropic.spot_intro q5 q9 3 _ 11 rfl rfl) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                        (Tropic.Lin.ofGood _ _ false q7 true _ _ q13 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q9 _ q7 _
                                        (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 3 _ 11 rfl rfl) _ _ q13 q7 _ (Tropic.spot_intro q5 q9 2 q7 11 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _ q20 :);
                                        (Tropic.Lin.finish q5 q9 false q7 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q9 2 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 11 3))))) q21 0 (@Tropic.checked q5 q9 _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q30) :);
                                        have q32 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q9 0 q8 11 rfl rfl) q31 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q32
                                        (Tropic.Pack.spot (Nat.pow 11 3)) q33 :); have q41 := (fun (q39 : Tropic.Cmp q5 q37 q7 q8) => Tropic.Step.cmp_link _ _ _ _ q39 q28 (Classical.byContradiction q30) :);
                                        have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q9 0 q8 11 rfl rfl) q41 :); have q46 := (fun (q36 : ¬Tropic.Cmp q5 q37 q7 q6) =>
                                        have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q9 1 q6 11 rfl rfl) q36 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q38
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q9 _ q7 _ q10) _ q43 :); (Tropic.Lin.finish _ _ _ _ true _
                                        (Tropic.spot_intro q5 q9 2 q7 11 rfl rfl) _ q44 0 (@Tropic.checked q5 q9 _ 11 rfl rfl) q28 :) :); have q49 := (fun (q35 : Tropic.Good q5 true false q6) => have q47 := (Tropic.Step.sign_zero _ _ q35
                                        (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ x) g) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q28 q47 :) :);
                                        (Tropic.Lin.finish q5 q9 true q6 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q34) 0 (@Tropic.checked q5 q9 _ 11 rfl rfl) q49 :)
                                      exact Classical.byContradiction q51))).bijective ?_).1
  rw [z.dim_V_mass hx,z.dim_X_mass hs]
  exact mul_le_mul_of_nonneg_left (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toParams
                                       let q3 := q2.toSettings
                                       let q4 := q3.G
                                       let q5 := Scale.res q4 x
                                       let q6 := Scale.res q4 (Slot.mu s)
                                       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                       let q10 := Scale.v q4
                                       let q11 := Slot.t s * Slot.ell s
                                       let q12 := Tropic.Step.one q9
                                       let q14 := Scale.R.val q6
                                       let q15 := Slot.mu s - q14
                                       let q17 := Scale.R.val q5
                                       let q18 := Tropic.Op.sub q9 q17 q14
                                       let q19 := HB.ell (Slot.I s)
                                       let q20 := Params.slotCap q2
                                       let q21 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                       let q22 := Params.floorWide q2
                                       let q23 := Scale.v (Params.d q2)
                                       let q24 := q3.bar
                                       let q25 := Scale.v q3.h
                                       let q26 := x - q17
                                       have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q28 := Tropic.Op.sub q9 (Scale.v ⊥) q21
                                       let q29 := Tropic.Op.sub q9 (Slot.t s) q20
                                       let q30 : (Tropic.Basis q9) := { base := 23, env := Tropic.fork q9 14 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q12) (Tropic.fork q9 1 (fun h => q11) fun h => Slot.t s))
                                                                          (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q19) fun h => Tropic.Step.cost q9 q20) (Tropic.fork q9 5 (fun h => q20) fun h => q21))) (Tropic.fork q9 10
                                                                          (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h => q22) fun h => Tropic.Step.cost q9 q22) (Tropic.fork q9 9 (fun h => q23) fun h => Tropic.Step.cost q9 q23))
                                                                          (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q24) fun h => q25) (Tropic.fork q9 13 (fun h => Tropic.Step.cost q9 q25) fun h => q10)))) (Tropic.fork q9 22
                                         (Tropic.fork q9 18 (Tropic.fork q9 16 (Tropic.fork q9 15 (fun h => Tropic.Step.cost q9 q10) fun h => q15) (Tropic.fork q9 17 (fun h => q18) fun h => q14)) (Tropic.fork q9 20 (Tropic.fork q9 19
                                         (fun h => q17) fun h => x - Slot.mu s) (Tropic.fork q9 21 (fun h => x) fun h => Tropic.Op.sub q9 (max (x - Slot.mu s) 0) (x - Slot.mu s)))) (Tropic.fork q9 26 (Tropic.fork q9 24 (Tropic.fork q9 23
                                         (fun h => max (x - Slot.mu s) 0) fun h => q26) (Tropic.fork q9 25 (fun h => 2) fun h => Tropic.Op.sub q9 q12 q19)) (Tropic.fork q9 28 (Tropic.fork q9 27 (fun h => Tropic.Op.sub q9 (Scale.v ⊥) 2)
                                         fun h => Scale.v ⊥) (Tropic.fork q9 29 (fun h => q28) fun h => q29)))) }
                                       have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q30 17 q18 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 18 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 19 q17 23 rfl rfl)
                                         (Tropic.Op.subRow q9 q17 q14)
                                       have q32 := Tropic.spot_intro q9 q30 20 (x - Slot.mu s) 23 rfl rfl
                                       have q33 := Tropic.Lin.radd _ _ _ _ q32 _ _ (Tropic.spot_intro q9 q30 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 21 x 23 rfl rfl) (Tropic.Op.subRow q9 x q11)
                                       have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q33
                                       have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q30 16 q15 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 18 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q11 23 rfl rfl)
                                         (Tropic.Op.subRow q9 q11 q14)
                                       have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q30 _ (@Tropic.Lin.radd q9 q30 q26 _ (@Tropic.spot_intro q9 q30 24 q26 23 rfl rfl) q17 _ (Tropic.spot_intro q9 q30 19 q17 23 rfl rfl) x _
                                         (Tropic.spot_intro q9 q30 21 x 23 rfl rfl) (@Tropic.Op.subRow q9 x q17))) _ q35
                                       have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q30 _ (@Tropic.Lin.radd q9 q30 _ _ (@Tropic.spot_intro q9 q30 22 _ 23 rfl rfl) _ _ q32 _ _ (@Tropic.spot_intro q9 q30 23 _ 23 rfl rfl)
                                         (@Tropic.Op.subRow q9 _ _))) _ q36
                                       have q38 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q37)
                                       have q39 := Tropic.spot_intro q9 q30 23 (max (x - Slot.mu s) 0) 23 rfl rfl
                                       let q44 := Tropic.Step.two q9
                                       let q54 := Scale.v q3.u
                                       have q55 := @Iff.mp _ (¬Tropic.Cmp q9 q54 q24 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                       let q56 := Scale.v q3.r
                                       have q57 := Tropic.Step.cmp_link q9 q56 q24 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q55)
                                       let q65 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q23 q56) q25) q10
                                       have q66 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q65)
                                       have q67 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q66)
                                       have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 11 q24 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                         (Tropic.Step.cmp_z _ _ _ _ q55) q67
                                       have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 11 q24 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (@Params.gaps_d q2))) q57 _ q68 (@Tropic.checked q9 q30 _ 23 rfl rfl)
                                       have q70 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                       have q71 := @Iff.mp _ (¬Tropic.Cmp q9 q56 q25 q12) (@Iff.refl _) (And.left (And.right q70))
                                       have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl)
                                       have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q72) _ (@Tropic.Mag.plus q9 q30 q65 _ (@Tropic.Mag.marked q9 q30 q65 q25 _ (@Tropic.spot_intro q9 q30 13 _ 23 rfl rfl)
                                         (@Tropic.Mag.rightMark q9 q65 _ q25 q66)) _ (@Tropic.Mag.weak q9 q30 q65 q44 q25 _ (Tropic.spot_intro q9 q30 12 q25 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q30 13 _ 23 rfl rfl)
                                         (@Tropic.Step.cost_lb q9 q25) (@Tropic.Step.cmp_z q9 q56 q25 q12 q71) (@Tropic.Mag.twoMark q9 q65)))
                                       have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 12 q25 23 rfl rfl) q71 q57 _ q73 (@Tropic.checked q9 q30 _ 23 rfl rfl)
                                       have q75 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q30 15 _ 23 rfl rfl) (@Tropic.Mag.rightMark q9 q65 _ q10 (Tropic.Mag.rootMark q9 q65))
                                       have q76 := @Iff.mp _ (¬Tropic.Cmp q9 q25 q10 q12) (@Iff.refl _) (@And.right _ _ (And.right q70))
                                       have q77 := Tropic.spot_intro q9 q30 15 (Tropic.Step.cost q9 q10) 23 rfl rfl
                                       have q78 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q9 q30 14 q10 23 rfl rfl) _ _ q77 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q9 q65)
                                       have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q72) _ (Tropic.Mag.plus _ _ _ _ q75 _ q78)
                                       have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 14 q10 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (And.right q70))) q57 _ q79 (@Tropic.checked q9 q30 _ 23 rfl rfl)
                                       have q81 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q74) q80
                                       have q83 := fun (q64 : ¬Tropic.Cmp q9 q10 x q12) => have q82 := (Tropic.Mag.joinOut _ _ _ _ q81 (@Tropic.Mag.forceOut q9 q30 q65 q10 q12 _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) x _
                                         (Tropic.spot_intro q9 q30 21 x 23 rfl rfl) q64 q57 _ (@Tropic.Mag.weak q9 q30 q65 q23 x _ (Tropic.spot_intro q9 q30 21 x 23 rfl rfl) q12 _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl)
                                         (@And.right _ _ hx) (@Tropic.Step.cmp_z q9 q10 x q12 q64) (@Tropic.Mag.leftMark q9 q65 q23 q56 (Tropic.Mag.leftMark _ _ _ _ q66))) (@Tropic.checked q9 q30 _ 23 rfl rfl)) :);
                                         (Tropic.Mag.finish _ _ q82 :)
                                       have q84 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 x) (Classical.byContradiction q83)
                                       have q85 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q12 q26) (@Iff.refl _) q84
                                       let q92 := Tropic.Step.zero q9
                                       have q93 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q9 q30 22 _ 23 rfl rfl) (Tropic.Op.maxX q9 (x - Slot.mu s) q92)
                                       have q107 := fun (q105 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q92 (Slot.t s)) (Slot.t_pos s)
                                         (Tropic.Step.of_zero q9 (Slot.t s) true q105)
                                       have q110 := fun (q108 : Tropic.Good q9 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q9 true true q19) (Tropic.Op.ltNot q9 q92 q19) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q9 q19 true q108)
                                       have q111 := Tropic.Step.prod_nz q9 (Slot.t s) q19 q11 rfl q107 q110
                                       have q112 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q30 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q11 23 rfl rfl) rfl q111
                                       let q113 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 q20) q22) q23) q56) q25
                                       have q114 := Tropic.Mag.leftMark q9 q113 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 q20) q22) q23) q56) q25 (Tropic.Mag.rootMark q9 q113)
                                       have q115 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q114)
                                       have q116 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q115)
                                       have q117 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q30 4 _ 23 rfl rfl) q116
                                       have q118 := @Iff.mp _ (¬Tropic.Cmp q9 q54 q20 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                       have q119 := Tropic.spot_intro q9 q30 4 (Tropic.Step.cost q9 q20) 23 rfl rfl
                                       have q120 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q9 q30 5 q20 23 rfl rfl) _ _ q119 (Tropic.Step.cost_lb q9 q20) (Tropic.Step.cmp_z _ _ _ _ q118) (Tropic.Mag.twoMark q9 q113)
                                       have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q112) _ (Tropic.Mag.plus _ _ _ _ q117 _ q120)
                                       have q123 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q30 25 2 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
                                       have q124 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q30 _ (@Tropic.Lin.radd q9 q30 _ _ (@Tropic.spot_intro q9 q30 26 _ 23 rfl rfl) q19 _ (Tropic.spot_intro q9 q30 3 q19 23 rfl rfl) q12 _
                                         (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) (@Tropic.Op.subRow q9 q12 q19))) 2
                                       have q125 := Tropic.spot_intro q9 q30 28 (Scale.v ⊥) 23 rfl rfl
                                       have q126 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q30 29 q28 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 6 q21 23 rfl rfl) _ _ q125 (Tropic.Op.subRow q9 (Scale.v ⊥) q21)
                                       have q127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q30 _ (@Tropic.Lin.radd q9 q30 _ _ (@Tropic.spot_intro q9 q30 27 _ 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 25 2 23 rfl rfl) _ _
                                         (@Tropic.spot_intro q9 q30 28 _ 23 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q126
                                       have q128 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q123 _ q124) _ q127
                                       have q131 := fun (q129 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q12 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q9 q19 q12) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q12 q19)
                                         (@Tropic.Step.sign_cover q9 _ q129))
                                       have q132 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q9 q30 26 _ 23 rfl rfl) (Classical.byContradiction q131)
                                       have q133 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 26)) q132 2
                                       have q134 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q128) _ q133
                                       have q135 := Tropic.spot_intro q9 q30 27 (Tropic.Op.sub q9 (Scale.v ⊥) 2) 23 rfl rfl
                                       have q136 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ _) Scale.v_bot)
                                       have q138 := @Iff.mp _ (Tropic.Good q9 false false q28) (Tropic.Op.eqSub q9 (Scale.v ⊥) q21) rfl
                                       have q139 := Tropic.Lin.ofGood q9 q30 true q19 true q28 (Tropic.Pack.spot (Nat.pow 23 29)) (Tropic.spot_intro q9 q30 29 q28 23 rfl rfl) (Tropic.Step.of_zero _ _ true q138)
                                       have q143 := fun (q122 : ¬Tropic.Promo q9 true q19 q21) => have q137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q30 6 q21 23 rfl rfl) q122 :); have q140 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))) q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 27))
                                         (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q135 q136) _ q140 :); (Tropic.Lin.finish q9 q30 true q19 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q9 q30 3 q19 23 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 25)) 1)
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 26)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27))
                                                                                                     (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 23 29)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))))
                                                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 26)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))))))
                                                                                                     (Tropic.Lin.plus _ _ _ _ _ q134 _ q141) 1 (@Tropic.checked q9 q30 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q92 q19) (HB.ell_pos
                                         (Slot.I s))) :)
                                       have q144 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q143)
                                       have q145 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q9 q30 6 q21 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                         (Tropic.Step.cmp_link _ q44 _ _ q144 q110) (Tropic.Mag.twoMark q9 q113)
                                       have q146 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q9 q30 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 6 q21 23 rfl rfl) q144 q110 (Tropic.Mag.twoMark q9 q113)
                                       have q149 := @Iff.mp _ (Tropic.Good q9 true true q29) (Tropic.Op.leSub q9 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ hs))
                                       have q150 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q9 q30 30 q29 23 rfl rfl) q149
                                       have q154 := fun (q147 : ¬Tropic.Cmp q9 q44 (Slot.t s) q20) => have q148 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q30 5 q20 23 rfl rfl) q147 :);
                                         have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 30))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q9 q30 _ _ _ (@Tropic.Lin.radd q9 q30 q29 _ (@Tropic.spot_intro q9 q30 30 q29 23 rfl rfl) q20 _ (Tropic.spot_intro q9 q30 5 q20 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 2
                                         (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q9 _ q20))) _ q151 :); (Tropic.Lin.finish q9 q30 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q9 q30 2 (Slot.t s) 23 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 30)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 30))))) q152 0 (@Tropic.checked q9 q30 _ 23 rfl rfl) (@Iff.mp _ _
                                         (Tropic.Op.ltNot q9 q92 (Slot.t s)) (Slot.t_pos s)) :)
                                       have q155 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 5 q20 23 rfl rfl) (Classical.byContradiction q154) q107
                                         (Tropic.Mag.twoMark q9 q113)
                                       have q156 := Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q146 _ q155)
                                       have q158 := @Iff.mp _ (¬Tropic.Cmp q9 q20 q22 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                       have q159 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q30 8 _ 23 rfl rfl) (@Tropic.Mag.rightMark q9 q113 _ q22 q115)
                                       have q160 := @Iff.mp _ (¬Tropic.Cmp q9 q54 q22 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                       have q161 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q9 q30 7 q22 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q30 8 _ 23 rfl rfl) (Tropic.Step.cost_lb q9 q22) (Tropic.Step.cmp_z _ _ _ _ q160)
                                         (Tropic.Mag.twoMark q9 q113)
                                       have q162 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q72) _ (Tropic.Mag.plus _ _ _ _ q159 _ q161)
                                       have q163 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 7 q22 23 rfl rfl) q158 q57 _ q162 (@Tropic.checked q9 q30 _ 23 rfl rfl)
                                       have q164 := @Iff.mp _ (¬Tropic.Cmp q9 q22 q23 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                       have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q72) _ (@Tropic.Mag.plus q9 q30 q113 _ (@Tropic.Mag.marked q9 q30 q113 q23 _ (@Tropic.spot_intro q9 q30 10 _ 23 rfl rfl)
                                         (@Tropic.Mag.rightMark q9 q113 _ q23 (Tropic.Mag.leftMark _ _ _ _ q114))) _ (@Tropic.Mag.weak q9 q30 q113 q44 q23 _ (Tropic.spot_intro q9 q30 9 q23 23 rfl rfl) _ _
                                         (@Tropic.spot_intro q9 q30 10 _ 23 rfl rfl) (@Tropic.Step.cost_lb q9 q23) (@Tropic.Step.cmp_z q9 q22 q23 q12 q164) (Tropic.Mag.twoMark q9 q113)))
                                       have q166 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 9 q23 23 rfl rfl) q164 q57 _ q165 (@Tropic.checked q9 q30 _ 23 rfl rfl)
                                       have q168 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 11 q24 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                         (Tropic.Step.cmp_z _ _ _ _ q55) (@Tropic.Mag.rightMark q9 q113 _ q56 q114)
                                       have q169 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 11 q24 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (@Params.gaps_d q2))) q57 _ q168 (@Tropic.checked q9 q30 _ 23 rfl rfl)
                                       have q170 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q72) _ (@Tropic.Mag.plus q9 q30 q113 _ (@Tropic.Mag.marked q9 q30 q113 q25 _ (@Tropic.spot_intro q9 q30 13 _ 23 rfl rfl)
                                         (@Tropic.Mag.rightMark q9 q113 _ q25 (Tropic.Mag.rootMark q9 q113))) _ (@Tropic.Mag.weak q9 q30 q113 q44 q25 _ (Tropic.spot_intro q9 q30 12 q25 23 rfl rfl) _ _
                                         (@Tropic.spot_intro q9 q30 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q9 q25) (@Tropic.Step.cmp_z q9 q56 q25 q12 q71) (Tropic.Mag.twoMark q9 q113)))
                                       have q171 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 12 q25 23 rfl rfl) q71 q57 _ q170 (@Tropic.checked q9 q30 _ 23 rfl rfl)
                                       have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q113 _ q72) _ (@Tropic.Mag.plus q9 q30 q113 _ (@Tropic.Mag.marked q9 q30 q113 q10 _ q77 (@Tropic.Mag.leftMark q9 q113 q10 q20
                                         (Tropic.Mag.leftMark _ _ _ _ q115))) _ (@Tropic.Mag.weak q9 q30 q113 q44 q10 _ (Tropic.spot_intro q9 q30 14 q10 23 rfl rfl) _ _ q77 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q76)
                                         (Tropic.Mag.twoMark q9 q113)))
                                       have q174 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 14 q10 23 rfl rfl) q76 q57 _ q173 (@Tropic.checked q9 q30 _ 23 rfl rfl)
                                       have q176 := fun (q1 : ¬q5 ≤ q6) => have q43 := (fun (q41 : Tropic.Good q9 false false q18) => have q42 := (@Iff.mpr _ (Tropic.Good q9 true true q18) (Tropic.Op.leSub q9 q17 q14)
                                         (Tropic.Step.of_zero _ _ true q41) :); (q1 (Iff.mpr (@RTrop.le q4 q5 q6) q42) :) :); have q50 := (fun (q47 : q17 = q14) => have q48 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                         (@Tropic.Op.eqSub q9 q17 q14) q47) :); have q49 := (@Iff.mpr _ (Tropic.Good q9 true true q18) (Tropic.Op.leSub q9 q17 q14) q48 :); (q1 (Iff.mpr (@RTrop.le q4 q5 q6) q49) :) :);
                                         have q51 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q5 q6) (Iff.mpr (@Iff.refl _) q50) :); have q53 := (fun (q46 : ¬Tropic.Cmp q9 q10 q12 q18) => @Iff.mp _ (¬¬Grow q10 1 (q17 - q14)) (@Iff.refl _) q51
                                         (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 17 q18 23 rfl rfl)
                                         (Classical.byContradiction q53) q57 (Tropic.Mag.rootMark q9 q10) :); have q61 := (fun (q40 : Tropic.Promo q9 true q18 (max (x - Slot.mu s) 0)) => have q45 := (Tropic.Step.cmp_link _ q44 _ _
                                         (Tropic.Step.promo_cmp _ _ _ _ q40) q43 :); have q59 := (Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q9 q30 17 q18 23 rfl rfl) _ _ q39 (Tropic.Step.promo_cmp _ _ _ _ q40) q43
                                         (Tropic.Mag.twoMark q9 q10) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q45 _
                                         (Tropic.Mag.plus _ _ _ _ q58 _ q59) (@Tropic.checked q9 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 23 23))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q61) :); have q88 := (fun (q63 : Tropic.Promo q9 false q18 q26) => have q86 := (Tropic.Step.cmp_link _ q44 _ _
                                         (Tropic.Step.promo_cmp _ _ _ _ q63) q43 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 24 q26 23 rfl rfl) _ _ (Tropic.spot_intro q9 q30 0 q12 23 rfl rfl) q85 q86 _
                                         (@Tropic.Mag.plus q9 q30 q10 _ q58 _ (@Tropic.Mag.weak q9 q30 q10 q44 q18 _ (Tropic.spot_intro q9 q30 17 q18 23 rfl rfl) q26 _ (Tropic.spot_intro q9 q30 24 q26 23 rfl rfl)
                                         (Tropic.Step.promo_cmp _ _ _ _ q63) q43 (Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :); have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro q9 q30 24 q26 23 rfl rfl) q88 :); have q97 := (fun (q95 : Tropic.Good q9 true true q18) => q1 (@Iff.mpr _ _ (@RTrop.le q4 q5 q6) (@Iff.mpr _ _
                                         (Tropic.Op.leSub q9 q17 q14) q95)) :); have q99 := (fun (q16 : ¬Tropic.Promo q9 true q18 q15) => have q90 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q30 16 q15 23 rfl rfl) q16 :);
                                         have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 24)) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q90 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                         (Nat.pow 23 22)) q93 _ q91 :); (Tropic.Lin.finish q9 q30 true q18 true (Tropic.Pack.spot (Nat.pow 23 17)) (@Tropic.spot_intro q9 _ 17 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 23 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))))) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 23 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))))
                                         (Tropic.Lin.plus _ _ _ _ _ q62 _ q94) 0 (@Tropic.checked q9 q30 _ 23 rfl rfl) q97 :) :); have q100 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99) :); have q102 := (fun
                                         (q13 : ¬Tropic.Cmp q9 q10 q12 q15) => have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 16 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 0 q12 23 rfl rfl) q13
                                         (Tropic.Step.cmp_link _ q44 _ _ q100 q43) _ (@Tropic.Mag.plus q9 q30 q10 _ q58 _ (@Tropic.Mag.weak q9 q30 q10 q44 q18 _ (Tropic.spot_intro q9 q30 17 q18 23 rfl rfl) q15 _
                                         (Tropic.spot_intro q9 q30 16 q15 23 rfl rfl) q100 q43 (Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q104 := (fun
                                         (q7 : Tropic.Cmp q9 q10 q11 q12) => @Iff.mp _ (¬Tropic.Cmp q9 q10 q12 q15) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) q7) (Classical.byContradiction q102) :);
                                         have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q104 q57 _ (Tropic.Mag.plus _ _ _ _ q121 _ q156)
                                         (@Tropic.checked q9 q30 _ 23 rfl rfl) :); have q167 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q157 q163) q166 :); have q172 := (Tropic.Mag.joinOut _ _ _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q167 q169) q171 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q172 q174) :)
                                       exact Classical.byContradiction q176)) z.unit_nonneg

theorem ev_surj {s x} (hs : z.Live s) (hx : z.Width x) (h : s.mu ≤ₐ[z.G.v] x) :
    (z.ev s x).Surjective := by
  rcases le_total s.mu x with g|g
  · exact z.ev_surj_large hs hx (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := z.toSettings
                                     let q3 := Scale.v q2.sharp
                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                     let q7 := Tropic.Step.two q6
                                     let q8 := Slot.mu s - x
                                     let q9 := max q8 0
                                     let q10 := Tropic.Op.sub q6 q9 q8
                                     let q13 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9
                                       (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                     have q14 := Tropic.spot_intro q6 q13 3 (Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) 7 rfl rfl
                                     have q15 := Tropic.spot_intro q6 q13 4 (Tropic.Step.zero q6) 7 rfl rfl
                                     have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) (Tropic.Op.subRow q6 q9 (Tropic.Step.zero q6))
                                     have q17 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                     have q18 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                     have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 (Tropic.Step.of_zero _ _ false q18)
                                     have q20 := Tropic.Lin.ofGood _ _ true q9 false _ _ q14 (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                                     have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 4)) q19 (Tropic.Pack.spot (Nat.pow 7 3)) q20
                                     have q23 := fun (q12 : ¬Tropic.Good q6 true false q9) => Tropic.Lin.finish q6 q13 true q9 false (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) q12
                                     have q25 := fun (q11 : Tropic.Promo q6 false q8 q9) => Tropic.Step.promo_sign _ _ _ _ q11 (Classical.byContradiction q23)
                                     have q26 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) q25
                                     have q32 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q10 _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q8 _ (@Tropic.spot_intro q6 q13 1 q8 7 rfl rfl) q9 _
                                       (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) (@Tropic.Op.subRow q6 q9 q8)))
                                     let q36 := Tropic.Step.one q6
                                     let q38 := q2.bar
                                     have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q38 q36) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                     have q40 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q38 q36 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q39)
                                     have q43 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 (Tropic.Step.of_zero _ _ true q18)
                                     have q67 := fun (q1 : ¬AlmostLE q3 (Slot.mu s) x) => have q37 := (fun (q35 : ¬Tropic.Cmp q6 q3 q36 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
                                       (Classical.byContradiction q37) q40 :); have q51 := (fun (q48 : Tropic.Good q6 true true q9) => have q49 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q23) q48 :);
                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q40 q49 :) :); have q53 := (fun (q42 : ¬Tropic.Good q6 false false q10) => have q44 := (Tropic.Op.maxComp q6 q8
                                       (Tropic.Step.zero q6) q42 :); have q45 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q9 (Tropic.Step.zero q6)) true q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 4))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q14 q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ _
                                       (@Tropic.Lin.ofZero q6 q13 _ q9 _ q16) _ q46 :); (Tropic.Lin.finish q6 q13 true q9 true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q47 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) q51 :) :); have q55 := (fun (q34 : Tropic.Cmp q6 q7 q9 q10) =>
                                       Tropic.Step.cmp_link _ _ _ _ q34 q41 (Classical.byContradiction q53) :); have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q55 :); have q59 := (fun
                                       (q31 : ¬Tropic.Cmp q6 q7 q9 q8) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 1 q8 7 rfl rfl) q31 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                       (Nat.pow 7 1)) q33 (Tropic.Pack.spot (Nat.pow 7 0)) q56 :); (Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q6 q13 2 q9 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q32 _ q57) 0
                                       (@Tropic.checked q6 q13 _ 7 rfl rfl) q41 :) :); have q62 := (fun (q30 : Tropic.Good q6 true false q8) => have q60 := (Tropic.Step.sign_zero _ _ q30 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ x) g) :);
                                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q41 q60 :) :); have q64 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                       (Tropic.spot_intro q6 q13 0 q10 7 rfl rfl) q4 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q27 :);
                                       have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q8 _ (@Tropic.Lin.radd q6 _ q10 _ (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 1 q8 7 rfl rfl) q9 _
                                       (@Tropic.spot_intro q6 _ 2 q9 7 rfl rfl) (@Tropic.Op.subRow q6 q9 q8))) _ q28 :); (Tropic.Lin.finish q6 q13 true q8 false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q8 7 rfl rfl)
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q29 0 (@Tropic.checked q6 q13 _ 7 rfl rfl) q62 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _
                                       (Classical.byContradiction q59) q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 (Classical.byContradiction q53) :)
                                     exact Classical.byContradiction q67))
  refine ((z.ev_inj_small hs hx (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := z.toSettings
                                     let q3 := Scale.v q2.sharp
                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                     let q6 := x - Slot.mu s
                                     let q7 := max q6 0
                                     let q8 := Tropic.Op.sub q5 q7 q6
                                     let q9 := Tropic.Step.zero q5
                                     let q10 := Tropic.Op.sub q5 q7 q9
                                     let q11 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => q10) fun h => q9)) }
                                     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 11 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
                                     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 11 rfl rfl) (Tropic.Op.subRow q5 q7 q9)
                                     have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                     have q15 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                     have q16 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q11 4 q9 11 rfl rfl) q15
                                     have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q14) (Tropic.Pack.spot (Nat.pow 11 4)) q16
                                     have q18 := @Iff.mp (x ≤ Slot.mu s) (Tropic.Good q5 true true q6) (Tropic.Op.leSub q5 x (Slot.t s * Slot.ell s)) g
                                     have q19 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q11 1 q6 11 rfl rfl) q18
                                     have q21 := Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q5 q11 4 q9 11 rfl rfl) rfl
                                     let q26 := Tropic.Step.one q5
                                     let q28 := q2.bar
                                     have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q28 q26) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                     have q30 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q28 q26 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29)
                                     have q45 := fun (q1 : ¬AlmostLE q3 x (Slot.mu s)) => have q27 := (fun (q25 : ¬Tropic.Cmp q5 q3 q26 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                       (Classical.byContradiction q27) q30 :); have q33 := (fun (q20 : ¬Tropic.Good q5 false false q8) => have q22 := (Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q5 q11 3 q10 11 rfl rfl)
                                       (Tropic.Op.maxComp q5 q6 q9 q20) :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q22 :);
                                       have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q7 _ q13) _ q23 :); (Tropic.Lin.finish q5 q11 false q7 true (Tropic.Pack.spot (Nat.pow 11 2))
                                       (Tropic.spot_intro q5 q11 2 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q24 0 (@Tropic.checked q5 q11 _ 11 rfl rfl) q31 :) :);
                                       have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :); have q35 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q11 0 q8 11 rfl rfl) q34 :);
                                       have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q35 :); have q43 := (fun
                                       (q37 : Tropic.Good q5 true true q10) => have q38 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q6 q9) q37 :); have q39 := (Tropic.Lin.ofGood _ _ false q7 true _ _
                                       (Tropic.spot_intro q5 q11 3 q10 11 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q21 (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 11 3))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q7 _ q13) _ q40 :); (Tropic.Lin.finish q5 q11 false q7 true (Tropic.Pack.spot (Nat.pow 11 2))
                                       (Tropic.spot_intro q5 q11 2 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q41 0 (@Tropic.checked q5 q11 _ 11 rfl rfl) q31 :) :);
                                       (Tropic.Lin.finish q5 q11 true q10 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q36) 0 (@Tropic.checked q5 q11 _ 11 rfl rfl) q43 :)
                                     exact Classical.byContradiction q45))).bijective ?_).2
  rw [z.dim_V_mass hx,z.dim_X_mass hs]
  exact mul_le_mul_of_nonneg_left (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toSettings
                                       let q3 := q2.G
                                       let q4 := Scale.res q3 (Slot.mu s)
                                       let q5 := Scale.res q3 x
                                       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                       let q9 := Scale.v q3
                                       let q10 := Slot.t s * Slot.ell s
                                       let q11 := Tropic.Step.one q8
                                       let q13 := Scale.R.val q4
                                       let q14 := Slot.mu s - q13
                                       let q16 := Scale.R.val q5
                                       let q17 := Tropic.Op.sub q8 q13 q16
                                       let q18 := x - q16
                                       let q19 := q2.bar
                                       let q20 := Scale.v q2.h
                                       let q21 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q10) (Tropic.fork q8 2 (fun h => q13) fun h => q14))
                                                                          (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q17) fun h => q16) (Tropic.fork q8 6 (fun h => Slot.mu s - x) fun h => x))) (Tropic.fork q8 11 (Tropic.fork q8 9
                                         (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 (max (Slot.mu s - x) 0) (Slot.mu s - x)) fun h => max (Slot.mu s - x) 0) (Tropic.fork q8 10 (fun h => q18) fun h => q19)) (Tropic.fork q8 13
                                         (Tropic.fork q8 12 (fun h => q20) fun h => Tropic.Step.cost q8 q20) (Tropic.fork q8 14 (fun h => q9) fun h => Tropic.Step.cost q8 q9))) }
                                       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q21 4 q17 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 5 q16 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 2 q13 21 rfl rfl)
                                         (Tropic.Op.subRow q8 q13 q16)
                                       have q23 := Tropic.spot_intro q8 q21 6 (Slot.mu s - x) 21 rfl rfl
                                       have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro q8 q21 7 x 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 1 q10 21 rfl rfl) (Tropic.Op.subRow q8 q10 x)
                                       have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q24
                                       have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q21 10 q18 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 5 q16 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 7 x 21 rfl rfl)
                                         (Tropic.Op.subRow q8 x q16)
                                       have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q21 _ (@Tropic.Lin.radd q8 q21 q14 _ (@Tropic.spot_intro q8 q21 3 q14 21 rfl rfl) q13 _ (Tropic.spot_intro q8 q21 2 q13 21 rfl rfl) q10 _
                                         (Tropic.spot_intro q8 q21 1 q10 21 rfl rfl) (@Tropic.Op.subRow q8 q10 q13))) _ q26
                                       have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q21 _ (@Tropic.Lin.radd q8 q21 _ _ (@Tropic.spot_intro q8 q21 8 _ 21 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q8 q21 9 _ 21 rfl rfl)
                                         (@Tropic.Op.subRow q8 _ _))) _ q27
                                       have q29 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q28)
                                       have q30 := Tropic.spot_intro q8 q21 9 (max (Slot.mu s - x) 0) 21 rfl rfl
                                       let q35 := Tropic.Step.two q8
                                       have q45 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q19 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                       let q46 := Scale.v q2.r
                                       have q47 := Tropic.Step.cmp_link q8 q46 q19 q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q45)
                                       let q56 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v (Params.d z.toParams)) q46) q20) q9
                                       have q57 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q56)
                                       have q58 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q57)
                                       have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 11 q19 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                         (Tropic.Step.cmp_z _ _ _ _ q45) q58
                                       have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 11 q19 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (@Params.gaps_d _))) q47 _ q59 (@Tropic.checked q8 q21 _ 21 rfl rfl)
                                       have q61 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                       have q62 := @Iff.mp _ (¬Tropic.Cmp q8 q46 q20 q11) (@Iff.refl _) (And.left (And.right q61))
                                       have q63 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl)
                                       have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q63) _ (@Tropic.Mag.plus q8 q21 q56 _ (@Tropic.Mag.marked q8 q21 q56 q20 _ (@Tropic.spot_intro q8 q21 13 _ 21 rfl rfl)
                                         (@Tropic.Mag.rightMark q8 q56 _ q20 q57)) _ (@Tropic.Mag.weak q8 q21 q56 q35 q20 _ (Tropic.spot_intro q8 q21 12 q20 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q21 13 _ 21 rfl rfl)
                                         (@Tropic.Step.cost_lb q8 q20) (@Tropic.Step.cmp_z q8 q46 q20 q11 q62) (@Tropic.Mag.twoMark q8 q56)))
                                       have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 12 q20 21 rfl rfl) q62 q47 _ q64 (@Tropic.checked q8 q21 _ 21 rfl rfl)
                                       have q66 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q21 15 _ 21 rfl rfl) (@Tropic.Mag.rightMark q8 q56 _ q9 (Tropic.Mag.rootMark q8 q56))
                                       have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q20 q9 q11) (@Iff.refl _) (@And.right _ _ (And.right q61))
                                       have q68 := Tropic.spot_intro q8 q21 15 (Tropic.Step.cost q8 q9) 21 rfl rfl
                                       have q69 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q21 14 q9 21 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q8 q56)
                                       have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q63) _ (Tropic.Mag.plus _ _ _ _ q66 _ q69)
                                       have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 14 q9 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (And.right q61))) q47 _ q70 (@Tropic.checked q8 q21 _ 21 rfl rfl)
                                       have q72 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q65) q71
                                       have q74 := fun (q55 : ¬Tropic.Cmp q8 q9 x q11) => have q73 := (Tropic.Mag.joinOut _ _ _ _ q72 (@Tropic.Mag.forceOut q8 q21 q56 q9 q11 _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) x _
                                         (Tropic.spot_intro q8 q21 7 x 21 rfl rfl) q55 q47 _ (@Tropic.Mag.weak q8 q21 q56 _ x _ (Tropic.spot_intro q8 q21 7 x 21 rfl rfl) q11 _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) (@And.right _ _ hx)
                                         (@Tropic.Step.cmp_z q8 q9 x q11 q55) (@Tropic.Mag.leftMark q8 q56 _ q46 (Tropic.Mag.leftMark _ _ _ _ q57))) (@Tropic.checked q8 q21 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q73 :)
                                       have q75 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q74)
                                       have q76 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q11 q18) (@Iff.refl _) q75
                                       let q82 := Tropic.Step.zero q8
                                       have q83 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q8 q21 8 _ 21 rfl rfl) (Tropic.Op.maxX q8 (Slot.mu s - x) q82)
                                       have q107 := fun (q105 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q82 (Slot.t s)) (Slot.t_pos s)
                                         (Tropic.Step.of_zero q8 (Slot.t s) true q105)
                                       let q109 := HB.ell (Slot.I s)
                                       have q111 := fun (q108 : Tropic.Good q8 false false q109) => @Iff.mp (0 < q109) (¬Tropic.Good q8 true true q109) (Tropic.Op.ltNot q8 q82 q109) (HB.ell_pos (Slot.I s))
                                         (Tropic.Step.of_zero q8 q109 true q108)
                                       have q114 := fun (q112 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q82 (Slot.t s)) (Slot.t_pos s)
                                         (Tropic.Step.sign_cover _ _ q112)
                                       have q117 := fun (q115 : ¬Tropic.Good q8 true false q109) => @Iff.mp (0 < q109) (¬Tropic.Good q8 true true q109) (Tropic.Op.ltNot q8 q82 q109) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q115)
                                       have q118 := Tropic.Step.prod_sign q8 (Slot.t s) q109 q10 rfl false false (Classical.byContradiction q114) (Classical.byContradiction q117)
                                       have q120 := fun (q104 : Tropic.Good q8 true true q10) => Tropic.Step.prod_nz q8 (Slot.t s) q109 q10 rfl q107 q111 (Tropic.Step.sign_zero _ _ q118 q104)
                                       have q124 := Tropic.Step.prod_nz q8 (Slot.t s) q109 q10 rfl q107 q111
                                       have q128 := fun (q1 : ¬q4 ≤ q5) => have q34 := (fun (q32 : Tropic.Good q8 false false q17) => have q33 := (@Iff.mpr _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q13 q16)
                                         (Tropic.Step.of_zero _ _ true q32) :); (q1 (Iff.mpr (@RTrop.le q3 q4 q5) q33) :) :); have q41 := (fun (q38 : q13 = q16) => have q39 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                         (@Tropic.Op.eqSub q8 q13 q16) q38) :); have q40 := (@Iff.mpr _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q13 q16) q39 :); (q1 (Iff.mpr (@RTrop.le q3 q4 q5) q40) :) :);
                                         have q42 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 q5) (Iff.mpr (@Iff.refl _) q41) :); have q44 := (fun (q37 : ¬Tropic.Cmp q8 q9 q11 q17) => @Iff.mp _ (¬¬Grow q9 1 (q13 - q16)) (@Iff.refl _) q42
                                         (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 4 q17 21 rfl rfl)
                                         (Classical.byContradiction q44) q47 (Tropic.Mag.rootMark q8 q9) :); have q51 := (fun (q31 : Tropic.Promo q8 true q17 (max (Slot.mu s - x) 0)) => have q36 := (Tropic.Step.cmp_link _ q35 _ _
                                         (Tropic.Step.promo_cmp _ _ _ _ q31) q34 :); have q49 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q21 4 q17 21 rfl rfl) _ _ q30 (Tropic.Step.promo_cmp _ _ _ _ q31) q34
                                         (Tropic.Mag.twoMark q8 q9) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q36 _ (Tropic.Mag.plus _ _ _ _ q48 _ q49)
                                         (@Tropic.checked q8 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q51) :); have q79 := (fun (q54 : Tropic.Promo q8 true q17 q18) => have q77 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q34 :);
                                         have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q21 10 q18 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) q76 q77 _ (@Tropic.Mag.plus q8 q21 q9 _ q48 _
                                         (@Tropic.Mag.weak q8 q21 q9 q35 q17 _ (Tropic.spot_intro q8 q21 4 q17 21 rfl rfl) q18 _ (Tropic.spot_intro q8 q21 10 q18 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q34
                                         (Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro q8 q21 10 q18 21 rfl rfl) q79 :); have q87 := (fun (q85 : Tropic.Good q8 true true q17) => q1 (@Iff.mpr _ _ (@RTrop.le q3 q4 q5) (@Iff.mpr _ _
                                         (Tropic.Op.leSub q8 q13 q16) q85)) :); have q89 := (fun (q15 : ¬Tropic.Promo q8 false q17 q14) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q21 3 q14 21 rfl rfl) q15 :);
                                         have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q80 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                         (Nat.pow 21 8)) q83 _ q81 :); (Tropic.Lin.finish q8 q21 true q17 true (Tropic.Pack.spot (Nat.pow 21 4)) (@Tropic.spot_intro q8 _ 4 q17 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))
                                         (Tropic.Lin.plus _ _ _ _ _ q52 _ q84) 0 (@Tropic.checked q8 q21 _ 21 rfl rfl) q87 :) :); have q90 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89) :); have q92 := (fun
                                         (q12 : ¬Tropic.Cmp q8 q9 q11 q14) => have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 q14 21 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 0 q11 21 rfl rfl) q12
                                         (Tropic.Step.cmp_link _ q35 _ _ q90 q34) _ (@Tropic.Mag.plus q8 q21 q9 _ q48 _ (@Tropic.Mag.weak q8 q21 q9 q35 q17 _ (Tropic.spot_intro q8 q21 4 q17 21 rfl rfl) q14 _
                                         (Tropic.spot_intro q8 q21 3 q14 21 rfl rfl) q90 q34 (Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q94 := (fun
                                         (q6 : Tropic.Cmp q8 q9 q10 q11) => @Iff.mp _ (¬Tropic.Cmp q8 q9 q11 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 _) q6) (Classical.byContradiction q92) :);
                                         have q98 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q89) :); have q100 := (fun (q97 : Tropic.Promo q8 true q10 q14) => Tropic.Step.promo_sign _ _ _ _ q97
                                         (Tropic.Step.sign_cover _ _ q98) :); have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q21 3 q14 21 rfl rfl) q100 :); have q122 := (fun (q95 : ¬Tropic.Promo q8 true q10 q13) =>
                                         have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q21 2 q13 21 rfl rfl) q95 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q96
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q21 _ q10 _ (@Tropic.Lin.radd q8 q21 q14 _
                                         (Tropic.spot_intro q8 q21 3 q14 21 rfl rfl) q13 _ (Tropic.spot_intro q8 q21 2 q13 21 rfl rfl) q10 _ (Tropic.spot_intro q8 q21 1 q10 21 rfl rfl) (@Tropic.Op.subRow q8 q10 q13))) _ q102 :);
                                         (Tropic.Lin.finish q8 q21 true q10 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q8 q21 1 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 21 3))))) q103 0 (@Tropic.checked q8 q21 _ 21 rfl rfl) q120 :) :); have q123 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122) :);
                                         have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q21 2 q13 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 0 q11 21 rfl rfl) (@Scale.R.mod q3 q4) (Tropic.Step.cmp_link _ q35 _ _ q123 q124)
                                         (Tropic.Mag.rootMark q8 q9) :); have q126 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q21 1 q10 21 rfl rfl) _ _ (Tropic.spot_intro q8 q21 2 q13 21 rfl rfl) q123 q124
                                         (Tropic.Mag.twoMark q8 q9) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) q94 q47 _
                                         (Tropic.Mag.plus _ _ _ _ q125 _ q126) (@Tropic.checked q8 q21 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q127 :)
                                       exact Classical.byContradiction q128)) z.unit_nonneg

end Plates
end OAI.NumberTheory.RankCircuits.Square
