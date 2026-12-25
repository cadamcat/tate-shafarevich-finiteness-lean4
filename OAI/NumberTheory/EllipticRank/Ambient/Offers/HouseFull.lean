-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Dues

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Advert
variable {z : Playhouse} (f : Advert z)

def boxOffice : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.boxOffice (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer
  (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (fixed ℝ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                             (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                             (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                             Flyer.boxOffice ρ.2) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                           exact Transfer.doneClose _ _ q14))

def slop :=
  z.high.overhead + 100 * hlog (4 + (z.high.overhead + z.n*f.y) +
    2 * (1*(z.n*f.s.t+1)))

variable {f}

lemma Fit.slop (h : f.Fit) : Ceiling.Tiny (f.slop / z.n) := by
  let x := 4 + (z.high.overhead + z.n*f.y) + 2 * (1*(z.n*f.s.t+1))
  have a : 1 ≤ x ∧ x ≤ (z.n : ℝˢ)^2 := by
    unfold x; (set_option backward.isDefEq.respectTransparency false in
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
               let q3 : (Hy ℝ) := hnatCast (Playhouse.n z)
               let q4 := q3 * y f
               have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q6 := Slot.t (s f)
               let q7 := q3 * q6
               let q8 := 4 + (Params.overhead (Playhouse.high z) + q4) + 2 * (1 * (q7 + 1))
               let q9 := q3 ^ 2
               have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q11 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
               let q12 := Tropic.Step.one q11
               let q13 := Tropic.Op.sub q11 q8 q9
               let q14 : (Tropic.Basis q11) := { base := 45, env := Tropic.fork q11 8 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => 4) fun h => q12) (Tropic.fork q11 2 (fun h => Params.overhead (Playhouse.high z))
                                                   fun h => q4)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Params.overhead (Playhouse.high z) + q4) fun h => 4 + (Params.overhead (Playhouse.high z) + q4)) (Tropic.fork q11 6 (fun h =>
                                                   q7) (Tropic.fork q11 7 (fun h => q7 + 1) fun h => 1 * (q7 + 1))))) (Tropic.fork q11 13 (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => 2 * (1 * (q7 + 1))) fun h => q8) (Tropic.fork q11 11
                 (fun h => Tropic.Op.sub q11 q12 q8) (Tropic.fork q11 12 (fun h => q13) fun h => q9))) (Tropic.fork q11 15 (Tropic.fork q11 14 (fun h => hnatCast (Playhouse.high z).T ^ 4) fun h => q3) (Tropic.fork q11 16 (fun h => hnatCast
                 (Playhouse.high z).T) (Tropic.fork q11 17 (fun h => y f) fun h => q6)))) }
               have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q14 0 4 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) _ _ (Tropic.Op.castRow q11 4)
               have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 2 _ 45 rfl rfl) q4 _ (@Tropic.spot_intro q11 q14 3 q4 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 4 _ 45 rfl rfl) rfl)
               have q17 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 q7 _ (@Tropic.spot_intro q11 q14 6 q7 45 rfl rfl) q12 _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) _ _
                 (@Tropic.spot_intro q11 q14 7 _ 45 rfl rfl) rfl)) 2
               have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 _ _ (Tropic.spot_intro q11 q14 0 4 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 4 _ 45 rfl rfl) _ _
                 (@Tropic.spot_intro q11 q14 5 _ 45 rfl rfl) rfl)) _ q17
               have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ q18
               have q20 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale q11 q14 _ _ (@Tropic.spot_intro q11 q14 8 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 7 _ 45 rfl rfl) 1 1 (@Tropic.Op.scaleMul q11 q12 _ _ 1 1 rfl
                 (@Tropic.Op.oneRow q11))) 2
               have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rscale q11 q14 _ _ (@Tropic.spot_intro q11 q14 9 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 8 _ 45 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ _ _ 1 2 rfl
                 (@Tropic.Op.castRow q11 2)))
               have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 5 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 9 _ 45 rfl rfl) q8 _
                 (@Tropic.spot_intro q11 q14 10 q8 45 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 11 _ 45 rfl rfl) q8 _ (@Tropic.spot_intro q11 q14 10 q8 45 rfl rfl) q12 _
                 (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) (@Tropic.Op.subRow q11 q12 q8)))
               have q23 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
               have q24 := Tropic.spot_intro q11 q14 2 (Params.overhead (Playhouse.high z)) 45 rfl rfl
               have q25 := Tropic.Lin.ofGood _ _ true q12 false _ _ q24 (@And.left _ _ (@Params.overhead_mod _))
               have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q23) (Tropic.Pack.spot (Nat.pow 45 2)) q25
               let q28 := Tropic.Step.zero q11
               have q30 := fun (q27 : ¬Tropic.Good q11 true false q3) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z).n) 0) (¬Tropic.Good q11 true true q3) (Tropic.Op.ltNot q11 q28 q3) (@And.left _ _ (@Settings.on_n _))
                 (Tropic.Step.sign_cover _ _ q27)
               have q31 := Tropic.Step.prod_sign q11 q3 (y f) q4 rfl false false (Classical.byContradiction q30) (@And.left _ _ (@span z f h))
               have q32 := Tropic.Lin.ofGood _ _ _ q12 false _ _ (Tropic.spot_intro q11 q14 3 q4 45 rfl rfl) q31
               have q35 := fun (q33 : ¬Tropic.Good q11 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q11 true true q6) (Tropic.Op.ltNot q11 q28 q6) (Slot.t_pos (s f)) (Tropic.Step.sign_cover _ _ q33)
               have q36 := Tropic.Step.prod_sign q11 q3 q6 q7 rfl false false (Classical.byContradiction q30) (Classical.byContradiction q35)
               have q37 := Tropic.Lin.ofGood _ _ _ q12 false _ _ (Tropic.spot_intro q11 q14 6 q7 45 rfl rfl) q36
               have q38 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 6)) q37 2
               have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q14 _ _ (Tropic.spot_intro q11 q14 0 4 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 4 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 5 _ 45 rfl rfl) rfl) _
                 (@Tropic.Lin.rzTimes q11 q14 _ (@Tropic.Lin.radd q11 q14 q7 _ (Tropic.spot_intro q11 q14 6 q7 45 rfl rfl) q12 _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 7 _ 45 rfl rfl) rfl) 2)
               have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q14 _ (@Tropic.Lin.rzNeg q11 q14 _ q15) _ (@Tropic.Lin.radd q11 q14 _ _ q24 q4 _ (Tropic.spot_intro q11 q14 3 q4 45 rfl rfl) _ _
                 (@Tropic.spot_intro q11 q14 4 _ 45 rfl rfl) rfl)) _ q41
               have q43 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q14 _ _ (@Tropic.spot_intro q11 q14 8 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 7 _ 45 rfl rfl) 1 1 (@Tropic.Op.scaleMul q11 q12 _ _ 1 1 rfl
                 (@Tropic.Op.oneRow q11)))
               have q44 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q14 _ _ (@Tropic.spot_intro q11 q14 9 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 8 _ 45 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ _ _ 1 2 rfl
                 (@Tropic.Op.castRow q11 2)))
               have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q43 2) _ q44
               have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 5 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 9 _ 45 rfl rfl) q8 _ (@Tropic.spot_intro q11 q14 10 q8 45 rfl rfl) rfl) _
                 (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 q13 _ (@Tropic.spot_intro q11 q14 12 q13 45 rfl rfl) q9 _ (Tropic.spot_intro q11 q14 13 q9 45 rfl rfl) q8 _ (@Tropic.spot_intro q11 q14 10 q8 45 rfl rfl)
                 (@Tropic.Op.subRow q11 q8 q9)))
               have q47 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
               let q49 := Tropic.Step.two q11
               let q51 := Scale.v Ceiling
               have q52 := @Iff.mp _ (¬Tropic.Cmp q11 q51 (hnatCast (Playhouse.high z).T) q12) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
               have q54 := fun (q50 : (Tropic.Good q11 false false (hnatCast (Playhouse.high z).T ^ 4) :)) => have q53 := (@Iff.mp (Tropic.Good q11 false false (hnatCast (Playhouse.high z).T ^ 4) :) (Tropic.Good q11 false false (hnatCast
                 (Playhouse.high z).T)) (@Tropic.Step.pow_zero_link q11 _ _ 3 rfl) q50 :); (Tropic.Step.cmp_z _ _ _ _ q52 q53 :)
               have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl)
               have q56 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q55) 7
               have q57 := @Iff.mp _ (¬Tropic.Cmp q11 q51 q3 (hnatCast (Playhouse.high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
               have q58 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 13 q9 45 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q57)
               have q59 := Tropic.Mag.ofUnit _ _ q51 _ (Tropic.Mag.negUnit _ _ _ q58)
               have q60 := Tropic.Mag.ofUnit _ _ q51 _ (@Tropic.Mag.negUnit q11 q14 _ (@Tropic.Mag.ofPow q11 q14 _ _ (@Tropic.spot_intro q11 q14 16 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 14 _ 45 rfl rfl) 4 rfl
                 (@Tropic.Step.cmp_z q11 q51 _ q12 q52)))
               have q61 := Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.times _ _ _ _ q60 2)
               have q62 := Tropic.spot_intro q11 q14 16 (hnatCast (Playhouse.high z).T) 45 rfl rfl
               have q63 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
               have q64 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 300000000) (Q 400000000) q12) (@Iff.refl _) (Q_gap q63)
               have q65 := Tropic.Step.cmp_link q11 (Scale.v (Playhouse.high z).h) (Q 400000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q64)
               have q66 := Tropic.Mag.strong _ _ q51 _ _ _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) _ _ q62 q52 q65
               have q69 := fun (q67 : Tropic.Good q11 false false q9) => Tropic.Step.cmp_z _ _ _ _ q57 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q3 q9 1 rfl) q67)
               have q75 := fun (q48 : Tropic.Cmp q11 q49 q9 q12) => have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q14 13 q9 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) q48 q69
                 (Tropic.Mag.twoMark q11 q51) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q66 8) _ q70 :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q11 q14 q51 q51 _ _
                 (@Tropic.spot_intro q11 q14 14 _ 45 rfl rfl) q3 _ (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) q57 q54) _ q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q61) _ q72 :);
                 have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q14 14 _ 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))) q54 _ q73
                 (@Tropic.checked q11 q14 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :)
               have q76 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) q75
               have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))) q76 6
               have q79 := And.right (@And.right _ _ (@And.right _ _ (@Playhouse.upper z)))
               have q84 := fun (q78 : Tropic.Cmp q11 q49 q9 (Params.overhead (Playhouse.high z))) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) q79 (Tropic.Step.cmp_link _ _ _ _ q78 q69)
                 (Tropic.Mag.rootMark q11 q51) :); have q81 := (Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q59 _ q80) :); have q82 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q14 q51 _ (Tropic.Mag.times _ _ _ _ q60 2) _
                 (@Tropic.Mag.strong q11 q14 q51 q51 _ _ (@Tropic.spot_intro q11 q14 14 _ 45 rfl rfl) q3 _ (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) q57 q54)) _ (@Tropic.Mag.plus q11 q14 q51 _ (Tropic.Mag.times _ _ _ _ q66 8) _
                 (@Tropic.Mag.weak q11 q14 q51 q49 q9 _ (Tropic.spot_intro q11 q14 13 q9 45 rfl rfl) _ _ q24 q78 q69 (Tropic.Mag.twoMark q11 q51))) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (@Tropic.spot_intro q11 q14 14 _ 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) q57 q54 _ (Tropic.Mag.plus _ _ _ _ q81 _ q82) (@Tropic.checked q11 q14 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :)
               have q85 := Tropic.Lin.plus _ _ _ _ _ q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q84)
               have q86 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q47) _ q85
               have q88 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q55) 3
               have q97 := fun (q87 : Tropic.Cmp q11 q49 q9 q4) => have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q14 q51 _ (@Tropic.Mag.ofMul q11 q14 q3 _ (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) _ _
                 (@Tropic.spot_intro q11 q14 17 _ 45 rfl rfl) q4 _ (Tropic.spot_intro q11 q14 3 q4 45 rfl rfl) rfl (@Tropic.Step.cmp_link q11 q49 q9 q4 q87 q69))) _ q59 :); have q92 := (fun (q90 : Tropic.Good q11 false false (y f)) =>
                 Tropic.Step.cmp_link _ _ _ _ q87 q69 (Tropic.Step.prod_right q11 q3 (y f) q4 rfl q90) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q14 17 (y f) 45 rfl rfl) _ _
                 (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) (@And.left _ _ (@And.right _ _ (@normal z f h))) q92 (Tropic.Mag.rootMark q11 q51) :); have q94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q60) _
                 (@Tropic.Mag.plus q11 q14 q51 _ (@Tropic.Mag.times q11 q14 q51 _ q66 4) _ (@Tropic.Mag.weak q11 q14 q51 q49 q9 _ (Tropic.spot_intro q11 q14 13 q9 45 rfl rfl) q4 _ (Tropic.spot_intro q11 q14 3 q4 45 rfl rfl) q87 q69
                 (Tropic.Mag.twoMark q11 q51))) :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q88 _ q89) _ q94 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q14 14 _ 45 rfl rfl) _ _
                 (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) q57 q54 _ q95 (@Tropic.checked q11 q14 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :)
               have q98 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q14 3 q4 45 rfl rfl) q97
               have q102 := fun (q100 : Tropic.Good q11 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q11 true true q6) (Tropic.Op.ltNot q11 q28 q6) (Slot.t_pos (s f)) (Tropic.Step.of_zero q11 q6 true q100)
               have q103 := Tropic.Step.prod_nz q11 q3 q6 q7 rfl (Tropic.Step.cmp_z _ _ _ _ q57) q102
               have q104 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 18 q6 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 6 q7 45 rfl rfl) rfl q103
               have q105 := Tropic.Mag.ofUnit _ _ q51 _ q104
               have q106 := Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q105 _ q59)
               have q107 := And.right (@And.right _ _ (@And.left _ _ (@normal z f h)))
               have q108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q14 18 q6 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 1 q12 45 rfl rfl) q107 q102 (Tropic.Mag.rootMark q11 q51)
               have q111 := fun (q99 : Tropic.Cmp q11 q49 q9 q7) => have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q60) _ (@Tropic.Mag.plus q11 q14 q51 _ (@Tropic.Mag.times q11 q14 q51 _ q66 4) _
                 (@Tropic.Mag.weak q11 q14 q51 q49 q9 _ (Tropic.spot_intro q11 q14 13 q9 45 rfl rfl) q7 _ (Tropic.spot_intro q11 q14 6 q7 45 rfl rfl) q99 q69 (Tropic.Mag.twoMark q11 q51))) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (@Tropic.spot_intro q11 q14 14 _ 45 rfl rfl) _ _ (Tropic.spot_intro q11 q14 15 q3 45 rfl rfl) q57 q54 _ (Tropic.Mag.plus _ _ _ _ q106 _ q109) (@Tropic.checked q11 q14 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :)
               have q112 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q14 6 q7 45 rfl rfl) q111
               have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q112 2
               have q119 := fun (q117 : Tropic.Good q11 true true q9) => Tropic.Step.cmp_z _ _ _ _ q57 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q3 q9 1 rfl) (@Tropic.Step.sign_zero q11 q9 (@Tropic.Step.pow_even q11 q3 q9 1 rfl) q117))
               have q121 := fun (q40 : ¬Tropic.Promo q11 false q9 q13) => have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q14 12 q13 45 rfl rfl) q40 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ q113 (Tropic.Pack.spot
                 (Nat.pow 45 12)) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q98 _ q115 :);
                 (Tropic.Lin.finish q11 q14 true q9 true (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.spot_intro q11 q14 13 q9 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
                    (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 1)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 8)) 1)
                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 7)) 1)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                    (Tropic.Pack.spot (Nat.pow 45 8)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))))))) (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) 2) (Tropic.Pack.spot (Nat.pow 45 12))))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q116) 0 (@Tropic.checked q11 q14 _ 45 rfl rfl) q119 :)
               have q122 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q121)
               have q123 := @Iff.mpr _ (Tropic.Good q11 true true q13) (Tropic.Op.leSub q11 q8 q9) (Tropic.Step.sign_cover _ _ q122)
               have q130 := fun (q1 : ¬(1 ≤ q8 ∧ q8 ≤ q9)) => have q125 := (fun (q39 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q12 q8)) => have q124 := (@Iff.mpr (1 ≤ q8) (Tropic.Good q11 true true (Tropic.Op.sub q11 q12 q8))
                 (Tropic.Op.leSub q11 q12 q8) (@Tropic.Step.sign_cover q11 _ q39) :); (q1 (And.intro q124 q123) :) :); have q126 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q11 q14 11 _ 45 rfl rfl)
                 (Classical.byContradiction q125) :); have q127 := (Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.spot (Nat.pow 45 11)) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 3)) q32 _ q127 :);
                 (Tropic.Lin.finish q11 q14 true q12 true (Tropic.Pack.spot (Nat.pow 45 1)) (@Tropic.spot_intro _ _ 1 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2))
                    (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot
                    (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 1)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 8)) 1) (Tropic.Pack.swap
                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 7)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 8)) 2))))
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))))))) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 6)) 2) (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q128) 4
                    (@Tropic.checked q11 q14 _ 45 rfl rfl) (Tropic.Step.pos_one q11) :)
               exact Classical.byContradiction q130)
  have b : 0 ≤ hlog x ∧ hlog x ≤ 2*hlog z.n := by
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 := fixed ℝ
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
                        have q5 := @Cash.Proof.normAtom (Obj.El q2) q4 (Params.overhead (Playhouse.high z))
                        let q6 : (Hy ℝ) := hnatCast (Playhouse.n z)
                        have q7 := @Cash.Proof.epsL (Obj.El q2) q4 (Cash.Proof.pre (y f) 1 Cash.Proof.eps)
                        have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q7) rfl
                        have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 q6) (@Cash.Proof.normAtom (Obj.El q2) q4 (y f)) q8
                        have q10 := Cash.Proof.normAdd _ _ _ _ _ q5 q9 (@Cash.Proof.aj _ _ _ _)
                        have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q4 4) q10 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                        have q12 := @Cash.Proof.normAtom (Obj.El q2) q4 (Slot.t (s f))
                        have q13 := @Cash.Proof.epsL (Obj.El q2) q4 (Cash.Proof.pre (Slot.t (s f)) 1 Cash.Proof.eps)
                        have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q13) rfl
                        have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 q6) q12 q14
                        have q16 := Cash.Proof.normAdd _ _ _ _ _ q15 (@Cash.Proof.normOne (Obj.El q2) q4) (@Cash.Proof.ajs _ _ _ _)
                        have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
                        let q18 := Cash.Proof.pre q6 1 (Cash.Proof.pre (Slot.t (s f)) 1 Cash.Proof.eps)
                        have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 q18) (@Eq.refl Bool true)
                        have q20 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
                        have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q4) q16 (Cash.Proof.mulR _ _ _ _ _ _ q17 q19 q20)
                        have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
                        have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 q18) rfl
                        let q24 := Cash.Proof.leaf ⟨2, 0, 0⟩ q18
                        have q25 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q24
                        have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q4 2) q21 (Cash.Proof.mulR _ _ _ _ _ _ q22 q23 q25)
                        have q27 := @Cash.Proof.aLeaf (Obj.El q2) q4 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                        let q28 := Cash.Proof.pre (Params.overhead (Playhouse.high z)) 1 Cash.Proof.eps
                        let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                        have q30 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q29
                        let q31 := Cash.Proof.pre q6 1 (Cash.Proof.pre (y f) 1 Cash.Proof.eps)
                        let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                        let q33 := Cash.Proof.node q32 q24
                        have q34 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q29) q33
                        have q35 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q27 q30) (@Cash.Proof.aj (Obj.El q2) q4 q32 q24) q34
                        have q36 := Cash.L.linkGiven _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q11 q26 q35) (@Cash.Proof.normAtom _ _ _)
                        have q37 := @Cash.L.linkOne (Obj.El q2) q4 Cash.L.HRules.hyperLaw
                        have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
                        have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q28) rfl
                        have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q31) (@Eq.refl Bool true)
                        have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q18) (@Eq.refl Bool true)
                        have q42 := @Cash.Proof.mulL (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 5⟩ q31) (Cash.Proof.leaf ⟨1, 0, 2⟩ q18) (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q32 q24 q33 q40 q41 (@Cash.Proof.aj (Obj.El q2) q4 q32 q24)
                        have q43 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q38 q39 q30) q42 q34
                        have q44 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q4 (⟨6, 0, 0⟩) rfl) q43 (@Cash.L.topD _ _ _)
                        have q45 := Cash.L.packD _ _ (@Cash.Proof.hpos (Obj.El q2) q4 (⟨1, 0, 0⟩) rfl)
                        have q46 := @Cash.Proof.cLeaf (Obj.El q2) q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El q2) q4) q46
                        have q48 := @Cash.Proof.aLeaf (Obj.El q2) q4 Cash.Proof.eps (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) rfl
                        have q49 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) q29
                        have q50 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                          ⟨5, 0, 0⟩ Cash.Proof.eps) q29) q48 q49
                        have q51 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) q29) q33
                        have q52 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q11 q26 q35) q47 (Cash.Proof.left0 _ _ _ _ _ q50 q51)
                        have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (And.left a)
                        have q54 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
                        have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q28) rfl
                        have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj _ _ _ _)
                        have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q31) rfl
                        have q58 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 4⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q18) rfl
                        let q59 := Cash.Proof.leaf ⟨1, 0, 4⟩ q31
                        let q60 := Cash.Proof.leaf ⟨2, 0, 4⟩ q18
                        have q61 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj (Obj.El q2) q4 q59 q60)
                        have q62 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 4⟩ q28)) (Cash.Proof.node q59 q60)
                        have q63 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Obj.El q2) q4 (⟨1, 0, 4⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q56 q61 q62) (Cash.L.packD _ _ q53)
                        have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q31) rfl
                        have q65 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 4⟩) (⟨5, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q18) rfl
                        have q66 := @Cash.Proof.mulL (Obj.El q2) _ q59 q60 (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) q32 q24 q33 q64 q65 (@Cash.Proof.aj (Obj.El q2) q4 q32 q24)
                        have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
                        have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q28) rfl
                        have q69 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q67 q68 q49) q66 q51
                        have q70 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q4 (⟨5, 0, 0⟩) rfl) q69 q63
                        have q71 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                        have q72 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q73 := hlog (4 + (Params.overhead (Playhouse.high z) + q6 * y f) + 2 * (1 * (q6 * Slot.t (s f) + 1)))
                        let q74 := Cash.Proof.pre q73 1 Cash.Proof.eps
                        have q75 := @Cash.Proof.cLeaf (Obj.El q2) q4 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 q73) q75
                        have q77 := @Cash.Proof.azl (Obj.El q2) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
                        have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q4) q76 q77
                        have q80 := @Cash.Proof.cLeaf (Obj.El q2) q4 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q81 := @Cash.Proof.aLeaf (Obj.El q2) q4 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                        have q82 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q81 q30) q34
                        have q83 := @Cash.Proof.azr (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74)
                        have q85 := fun (q1 : ¬0 ≤ hlog x) => have q79 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q78 (Cash.Proof.negLE _ _ _ q1) :);
                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ q36 q37 q82 q83 _ 1 _ 2 q44 q45 q70 (Cash.L.negD _ _ 1 q80 (Cash.L.packD _ _ q79)) (@Eq.refl Bool true) :)
                        exact Classical.byContradiction q85)
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 := fixed ℝ
                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q4 : (Hy ℝ) := hnatCast (Playhouse.n z)
                        let q5 := hlog q4
                        have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                        have q8 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                        have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                        let q10 := Cash.Proof.pre q5 1 Cash.Proof.eps
                        have q11 := @Cash.Proof.aLeaf (Obj.El q2) q7 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q12 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q4) (@Cash.Proof.normAtom (Obj.El q2) q7 q5)
                        let q13 := Cash.Proof.pre q4 2 Cash.Proof.eps
                        let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                        have q15 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q14
                        have q16 := @Cash.Proof.cLeaf (Obj.El q2) q7 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        let q17 := Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps
                        let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                        have q19 := Cash.Proof.left1 _ _ _ _ _ q16 (@Cash.Proof.azr (Obj.El q2) q7 q18)
                        have q20 := Cash.L.packD _ _ (Cash.L.sqLinked _ _ _ _ _ _ q12 q15 q9 q11 q19)
                        have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q17) rfl
                        have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q10) rfl
                        have q23 := Cash.Proof.mulL _ _ _ _ _ _ q21 q22 (@Cash.Proof.aj _ _ _ _)
                        have q24 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ q20) q23
                        have q25 := @Cash.Proof.cLeaf (Obj.El q2) q7 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ _ q5 _ _ _ (@Cash.Proof.normNat _ _ 2) (@Cash.Proof.normAtom (Obj.El q2) q7 q5) (@Cash.Proof.mLeaf _ _ _ q10 q10 _ _ _
                          (@Cash.Proof.epsL _ _ q10) rfl)) q25
                        have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                        let q28 := hlog (4 + (Params.overhead (Playhouse.high z) + q4 * y f) + 2 * (1 * (q4 * Slot.t (s f) + 1)))
                        let q29 := Cash.Proof.pre q28 1 Cash.Proof.eps
                        let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                        have q31 := @Cash.Proof.aj (Obj.El q2) q7 q30 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)
                        have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q28) q26 q31
                        have q35 := @Cash.Proof.normAtom (Obj.El q2) q7 (Params.overhead (Playhouse.high z))
                        have q36 := @Cash.Proof.epsL (Obj.El q2) q7 (Cash.Proof.pre (y f) 1 Cash.Proof.eps)
                        have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q36) rfl
                        have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q4) (@Cash.Proof.normAtom (Obj.El q2) q7 (y f)) q37
                        have q39 := Cash.Proof.normAdd _ _ _ _ _ q35 q38 (@Cash.Proof.aj _ _ _ _)
                        have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q7 4) q39 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                        have q41 := @Cash.Proof.normAtom (Obj.El q2) q7 (Slot.t (s f))
                        have q42 := @Cash.Proof.epsL (Obj.El q2) q7 (Cash.Proof.pre (Slot.t (s f)) 1 Cash.Proof.eps)
                        have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q42) rfl
                        have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q4) q41 q43
                        have q45 := Cash.Proof.normAdd _ _ _ _ _ q44 (@Cash.Proof.normOne (Obj.El q2) q7) (@Cash.Proof.ajs _ _ _ _)
                        have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        let q47 := Cash.Proof.pre q4 1 (Cash.Proof.pre (Slot.t (s f)) 1 Cash.Proof.eps)
                        have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 q47) (@Eq.refl Bool true)
                        have q49 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
                        have q50 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q7) q45 (Cash.Proof.mulR _ _ _ _ _ _ q46 q48 q49)
                        have q51 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 q47) rfl
                        let q53 := Cash.Proof.leaf ⟨2, 0, 0⟩ q47
                        have q54 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q53
                        have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q7 2) q50 (Cash.Proof.mulR _ _ _ _ _ _ q51 q52 q54)
                        have q56 := @Cash.Proof.aLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                        let q57 := Cash.Proof.pre (Params.overhead (Playhouse.high z)) 1 Cash.Proof.eps
                        let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                        have q59 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q58
                        let q60 := Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q58
                        let q61 := Cash.Proof.pre q4 1 (Cash.Proof.pre (y f) 1 Cash.Proof.eps)
                        let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                        have q63 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q56 q59) (@Cash.Proof.aj (Obj.El q2) q7 q60 q62)
                        have q64 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q60 q62) q53
                        have q65 := Cash.Proof.normAdd _ _ _ _ _ q40 q55 (Cash.Proof.right0 _ _ _ _ _ q63 q64)
                        have q66 := Cash.L.linkGiven _ _ _ q65 (@Cash.Proof.normAtom (Obj.El q2) q7 q28)
                        have q67 := @Cash.Proof.cLeaf (Obj.El q2) q7 q47 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q68 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                        have q69 := @Cash.Proof.cLeaf (Obj.El q2) q7 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q71 := @Cash.Proof.cLeaf (Obj.El q2) q7 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
                        have q73 := @Cash.Proof.left0 (Obj.El q2) _ q72 q14 q62 Cash.Proof.z q14 q71 (@Cash.Proof.azl (Obj.El q2) q7 q14)
                        have q74 := Cash.Proof.both _ _ _ _ _ _ _ q70 q73 (@Cash.Proof.azl (Obj.El q2) q7 q14)
                        have q75 := Cash.Proof.both _ _ _ _ _ _ _ q74 q67 (@Cash.Proof.azr (Obj.El q2) q7 q14)
                        have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q61) (@Eq.refl Bool true)
                        have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
                        have q79 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q59) q76 (@Cash.Proof.aj (Obj.El q2) q7 q60 q62)
                        have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q47) (@Eq.refl Bool true)
                        let q81 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 5⟩ q57)
                        let q82 := Cash.Proof.leaf ⟨1, 0, 5⟩ q61
                        let q83 := Cash.Proof.leaf ⟨1, 0, 2⟩ q47
                        have q84 := @Cash.Proof.mulL (Obj.El q2) _ (Cash.Proof.node q81 q82) q83 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q60 q62) q53 (Cash.Proof.node (Cash.Proof.node q60 q62) q53) q79 q80 q64
                        have q86 := @Cash.L.linkOne (Obj.El q2) q7 Cash.L.HRules.hyperLaw
                        have q87 := @Cash.Proof.aLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                        let q88 := Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) q58
                        have q89 := @Cash.Proof.left0 (Obj.El q2) _ q88 q62 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q60 (Cash.Proof.node q60 q62) (Cash.Proof.left0 _ _ _ _ _ q87 q59) (@Cash.Proof.aj (Obj.El q2) q7 q60 q62)
                        have q90 := Cash.L.packD _ _ (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 0⟩) rfl)
                        have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 4⟩) (⟨5, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q47) rfl
                        have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q61) rfl
                        have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
                        have q95 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) q58
                        have q96 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95) q92 (@Cash.Proof.aj (Obj.El q2) q7 q88 q62)
                        have q97 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q88 q62) q53
                        have q98 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 4⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q47) rfl
                        have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q61) rfl
                        have q100 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
                        have q102 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj _ _ _ _)
                        let q103 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 4⟩ q57)
                        let q104 := Cash.Proof.leaf ⟨1, 0, 4⟩ q61
                        have q105 := Cash.Proof.mulL _ _ _ _ _ _ q102 q99 (@Cash.Proof.aj (Obj.El q2) q7 q103 q104)
                        have q106 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q103 q104) (Cash.Proof.leaf ⟨2, 0, 4⟩ q47)
                        have q107 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El q2) q7) q107
                        have q109 := @Cash.Proof.aLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) rfl
                        have q110 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps) q88 q109 q95
                        have q111 := @Cash.Proof.left0 (Obj.El q2) _ q60 q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q88 (Cash.Proof.node q88 q62) q110 (@Cash.Proof.aj (Obj.El q2) q7 q88 q62)
                        have q112 := Cash.Proof.normSub _ _ _ _ _ q65 q108 (Cash.Proof.left0 _ _ _ _ _ q111 q97)
                        have q113 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q112 (And.left a)
                        have q114 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 4⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q105 q98 q106) (Cash.L.packD _ _ q113)
                        have q115 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q7 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q96 q91 q97) q114
                        have q117 := fun (q85 : Cash.L.D (Cash.Proof.node (Cash.Proof.node q81 q82) q83) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q66 q86 (Cash.Proof.left0 _ _ _ _ _ q89 q64) (@Cash.Proof.azr (Obj.El q2) q7 q30) _ 1 _ _
                          (@Cash.L.posScaleD _ _ _ _ _ 6 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨6, 0, 0⟩) rfl) q84 q85) q90 q115 (@Cash.L.topD (Obj.El q2) q7 q30) rfl
                        have q118 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q7 (⟨6, 0, 0⟩) rfl) q84 (Cash.L.refute _ _ q117)
                        have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
                        have q121 := Cash.Proof.mulL _ _ _ _ _ _ q119 q120 (@Cash.Proof.aj _ _ _ _)
                        have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨6, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q61) rfl
                        have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q13) rfl
                        let q124 := Cash.Proof.node q72 q14
                        have q125 := @Cash.Proof.mulL (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 5⟩ q61) (Cash.Proof.leaf ⟨1, 0, 5⟩ q13) (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q72 q14 q124 q122 q123 (@Cash.Proof.aj (Obj.El q2) q7 q72 q14)
                        let q126 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
                        have q127 := Cash.Proof.mulL _ _ _ _ _ _ q121 q125 (@Cash.Proof.aj (Obj.El q2) q7 q126 q124)
                        have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨6, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q47) rfl
                        have q129 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q126 q124) (Cash.Proof.leaf ⟨0, 2, 0⟩ q47)
                        have q130 := @Cash.Proof.cLeaf (Obj.El q2) q7 q47 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                        have q131 := @Cash.Proof.cLeaf (Obj.El q2) q7 q57 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                        have q132 := Cash.Proof.both _ _ _ _ _ _ _ q107 q131 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q133 := @Cash.Proof.cLeaf (Obj.El q2) q7 q61 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                        have q134 := @Cash.Proof.cLeaf (Obj.El q2) q7 q13 (⟨0, 1, 5⟩) (⟨1, 0, 5⟩) rfl
                        let q135 := Cash.Proof.leaf ⟨0, 1, 5⟩ q13
                        have q136 := @Cash.Proof.both (Obj.El q2) _ q82 q135 (Cash.Proof.leaf ⟨0, 1, 5⟩ q61) (Cash.Proof.leaf ⟨1, 0, 5⟩ q13) Cash.Proof.z Cash.Proof.z Cash.Proof.z q133 q134 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q137 := Cash.Proof.both _ _ _ _ _ _ _ q132 q136 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q138 := Cash.Proof.both _ _ _ _ _ _ _ q137 q130 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q139 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 2⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q47) rfl
                        have q140 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
                        have q142 := Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@Cash.Proof.aj _ _ _ _)
                        have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q61) rfl
                        have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q13) rfl
                        let q145 := Cash.Proof.node q82 q135
                        have q146 := @Cash.Proof.mulL (Obj.El q2) _ q62 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 5⟩ Cash.Proof.eps) q82 q135 q145 q143 q144 (@Cash.Proof.aj (Obj.El q2) q7 q82 q135)
                        have q147 := Cash.Proof.mulL _ _ _ _ _ _ q142 q146 (@Cash.Proof.aj (Obj.El q2) q7 q81 q145)
                        have q148 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q81 q145) q83
                        have q149 := @Cash.Proof.cLeaf (Obj.El q2) q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q150 := Cash.Proof.both _ _ _ _ _ _ _ q71 q149 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q151 := Cash.Proof.both _ _ _ _ _ _ _ q70 q150 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q152 := Cash.Proof.both _ _ _ _ _ _ _ q151 q67 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q153 := @Cash.Proof.cLeaf (Obj.El q2) q7 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q154 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                        have q155 := @Cash.Proof.cLeaf (Obj.El q2) q7 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q156 := Cash.Proof.both _ _ _ _ _ _ _ q154 q155 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q157 := Cash.Proof.both _ _ _ _ _ _ _ q156 q153 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q158 := @Cash.Proof.cLeaf (Obj.El q2) q7 q47 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q159 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.node q60 q62) q53 (Cash.Proof.node q126 q72) (Cash.Proof.leaf ⟨0, 2, 0⟩ q47) Cash.Proof.z Cash.Proof.z Cash.Proof.z q157 q158 (@Cash.Proof.azl
                          (Obj.El q2) q7 Cash.Proof.z)
                        have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.powDouble _ _ q4 1 _ q14 (@Cash.Proof.normPowOne _ _ q4 _ (@Cash.Proof.normAtom (Obj.El q2) q7 q4)) q9) (Cash.Proof.normNeg _ _ _ q65 q159)
                          (@Cash.Proof.right0 _ _ _ _ q14 _ _ (@Cash.Proof.right1 _ _ q126 q72 q14 q124 _ (@Cash.Proof.ajs _ _ q14 q72) (@Cash.Proof.aj (Obj.El q2) q7 q126 q124)) q129)
                        have q161 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q160 (And.right a)
                        have q162 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 5⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q147 q139 q148) (Cash.L.negD _ _ 5 q152 (Cash.L.packD _ _ q161))
                        have q163 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨6, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q127 q128 q129) (Cash.L.negD _ _ _ q138 q162)
                        have q164 := @Cash.Proof.cLeaf (Obj.El q2) q7 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q165 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q18 q30 Cash.Proof.z q18 q164 (@Cash.Proof.azl (Obj.El q2) q7 q18)
                        have q166 := @Cash.Proof.cLeaf (Obj.El q2) q7 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q167 := @Cash.Proof.cLeaf (Obj.El q2) q7 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q168 := Cash.Proof.both _ _ _ _ _ _ _ q166 q167 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q170 := fun (q34 : Cash.L.D (Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q66 q75 q165 _ _ _ 2 (@Cash.L.topD (Obj.El q2) q7 q14) q118 q163
                          (Cash.L.negD _ _ _ q168 q34) (@Eq.refl Bool true)
                        have q171 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q18) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q168 (Cash.L.refute _ _ q170))
                        have q174 := fun (q1 : ¬hlog x ≤ 2 * q5) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (@Cash.Proof.negLE _ _ _ _ q1) :); have q172 := (Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _
                          (Cash.L.packD _ _ q33)) q171 (@Cash.Proof.both _ _ q30 _ _ q18 _ _ _ q166 (@Cash.Proof.ajs _ _ _ q18) (@Cash.Proof.azl _ _ _)) :); have q173 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q172
                          (@Cash.Proof.both _ _ _ _ q18 _ _ _ _ q167 q25 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q173 :)
                        exact Classical.byContradiction q174))
  change Ceiling.Tiny ((z.high.overhead + 100 * hlog x) / z.n)
  rw [z.facts.2.1] at b
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   let q3 := Params.overhead (Playhouse.high z) + 100 * hlog x
   let q4 := q3 / hnatCast (Playhouse.n z)
   have q5 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 300000000) (Q 400000000) q8) (@Iff.refl _) (Q_gap q5)
   have q10 := Tropic.Step.cmp_link q7 (Scale.v (Playhouse.high z).h) (Q 400000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q11 := hlog (Q 1000000000)
   let q12 := Q 0
   let q13 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 510000001) (Scale.v Ceiling)) q11) q12) (Q 200000000)) (Q 300000000)) (Q 400000000))
     (Q 510000000)
   let q14 := Q 700000000
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 := Tropic.Op.sub q7 (hlog x) (2 * q11)
   let q17 : (Tropic.Basis q7) := { base := 1007, env := Tropic.fork q7 13 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q14) fun h => hnatCast (Playhouse.n z))) (Tropic.fork q7 4
                                      (Tropic.fork q7 3 (fun h => Tropic.Op.inv q7 (hnatCast (Playhouse.n z))) fun h => q3) (Tropic.fork q7 5 (fun h => q4) fun h => hnatCast (Playhouse.high z).T))) (Tropic.fork q7 9 (Tropic.fork q7 7
                                      (fun h => hnatCast (Playhouse.high z).T ^ 4) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q11) fun h => q11)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q16) fun h => q12) (Tropic.fork q7 12
                                      (fun h => Tropic.Step.cost q7 q12) fun h => Q 200000000)))) (Tropic.fork q7 20 (Tropic.fork q7 16 (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Q 200000000)) (Tropic.fork q7 15 (fun h =>
     Q 300000000) fun h => Tropic.Step.cost q7 (Q 300000000))) (Tropic.fork q7 18 (Tropic.fork q7 17 (fun h => Q 400000000) fun h => Tropic.Step.cost q7 (Q 400000000)) (Tropic.fork q7 19 (fun h => Q 510000000) fun h => Tropic.Step.cost q7
     (Q 510000000)))) (Tropic.fork q7 23 (Tropic.fork q7 21 (fun h => Q 510000001) (Tropic.fork q7 22 (fun h => Tropic.Step.cost q7 (Q 510000001)) fun h => Tropic.Op.sub q7 (hnatCast (Playhouse.high z).T) q14)) (Tropic.fork q7 25
     (Tropic.fork q7 24 (fun h => 100 * hlog x) fun h => hlog x) (Tropic.fork q7 26 (fun h => Params.overhead (Playhouse.high z)) fun h => 2 * q11)))) }
   have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl)
   have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q18) 5
   have q20 := Tropic.spot_intro q7 q17 2 (hnatCast (Playhouse.n z)) 1007 rfl rfl
   have q21 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v Ceiling) (hnatCast (Playhouse.n z)) (hnatCast (Playhouse.high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have q22 := Tropic.Mag.ofInv _ _ _ _ q20 _ _ (@Tropic.spot_intro q7 q17 3 _ 1007 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q21)
   have q23 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q22)
   have q24 := Tropic.Op.divRow q7 q3 (hnatCast (Playhouse.n z))
   have q30 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q13 _ _ (@Tropic.Mag.leftMark q7 q13 _ _ (@Tropic.Mag.rootMark q7 q13)))
   have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
   have q32 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
   have q34 := Tropic.spot_intro q7 q17 6 (hnatCast (Playhouse.high z).T) 1007 rfl rfl
   have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v Ceiling) (hnatCast (Playhouse.high z).T) q8) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
   have q36 := Tropic.Mag.ofPow _ _ _ _ q34 _ _ (@Tropic.spot_intro q7 q17 7 _ 1007 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q35)
   have q37 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q36)
   have q40 := fun (q38 : (Tropic.Good q7 false false (hnatCast (Playhouse.high z).T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q35 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ _ 3 rfl) q38)
   have q41 := Tropic.Mag.strong _ _ q13 _ _ _ (@Tropic.spot_intro q7 q17 7 _ 1007 rfl rfl) _ _ q20 q21 q40
   have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 8 _ 1007 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ q11 q31)
   let q46 := Tropic.Step.zero q7
   have q48 := fun (q45 : Tropic.Good q7 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q46 q11) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q7 q11 true q45)
   let q49 := Tropic.Step.two q7
   have q50 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q17 9 q11 1007 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 8 _ 1007 rfl rfl) (Tropic.Step.cost_lb q7 q11) q48 (Tropic.Mag.twoMark q7 q13)
   have q51 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have q52 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 510000001) q14 q8) (@Iff.refl _) (Q_gap q51)
   have q53 := Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q14 1007 rfl rfl) q52 q10
   have q54 := Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.times _ _ _ _ q53 3)
   have q56 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 23 _ 1007 rfl rfl) q14 _ (Tropic.spot_intro q7 q17 1 q14 1007 rfl rfl) _ _ q34
     (@Tropic.Op.subRow q7 _ q14)))
   have q57 := Tropic.spot_intro q7 q17 23 (Tropic.Op.sub q7 (hnatCast (Playhouse.high z).T) q14) 1007 rfl rfl
   have q58 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@QN_cast _))
   have q61 := fun (q55 : ¬Tropic.Cmp q7 q49 q14 (hnatCast (Playhouse.high z).T)) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q34 q55)
     (Tropic.Pack.spot (Nat.pow 1007 23)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q57 q58) :); (Tropic.Lin.finish q7 q17 true q14 true (Tropic.Pack.spot (Nat.pow 1007 1)) (Tropic.spot_intro q7 q17 1 q14 1007 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 23)) (Tropic.Pack.spot (Nat.pow 1007 1))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 1007 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 6))) (Tropic.Pack.spot
                                                                                             (Nat.pow 1007 23)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q59) 0 (@Tropic.checked q7 q17 _ 1007 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q46 q14)
     (@And.left _ _ (@Q_large _))) :)
   have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q14 1007 rfl rfl) _ _ q34 (Classical.byContradiction q61) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q7 q13)
   have q64 := Tropic.spot_intro q7 q17 24 (100 * hlog x) 1007 rfl rfl
   have q65 := Tropic.spot_intro q7 q17 25 (hlog x) 1007 rfl rfl
   have q66 := Tropic.Op.scaleMul q7 100 (hlog x) (100 * hlog x) 1 100 rfl (Tropic.Op.castRow q7 100)
   have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q64 _ _ q65 _ _ q66) _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 26 _ 1007 rfl rfl) _ _ q64 q3 _
     (Tropic.spot_intro q7 q17 4 q3 1007 rfl rfl) rfl))
   have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale q7 q17 _ _ (@Tropic.spot_intro q7 q17 27 _ 1007 rfl rfl) q11 _ (Tropic.spot_intro q7 q17 9 q11 1007 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ q11 _ 1 2 rfl
     (@Tropic.Op.castRow q7 2))) 100
   have q69 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q16 _ (Tropic.spot_intro q7 q17 10 q16 1007 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 27 _ 1007 rfl rfl) _ _ q65 (@Tropic.Op.subRow q7 _ _))) 100
   have q70 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69)
   have q71 := Tropic.spot_intro q7 q17 26 (Params.overhead (Playhouse.high z)) 1007 rfl rfl
   have q74 := And.right (@And.right _ _ (@And.right _ _ (@Playhouse.upper z)))
   have q92 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
   have q93 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 12 _ 1007 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ q12 (Tropic.Mag.leftMark _ _ _ _ q30))
   have q96 := fun (q94 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 q46 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q12 true q94)
   have q97 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q7 q17 11 q12 1007 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 12 _ 1007 rfl rfl) (Tropic.Step.cost_lb q7 q12) q96 (Tropic.Mag.twoMark q7 q13)
   have q98 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q18) _ (Tropic.Mag.plus _ _ _ _ q93 _ q97)
   have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ (Tropic.spot_intro q7 q17 11 q12 1007 rfl rfl) q92 q10 _ q98 (@Tropic.checked q7 q17 _ 1007 rfl rfl)
   have q101 := Tropic.spot_intro q7 q17 13 (Q 200000000) 1007 rfl rfl
   have q102 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 14 _ 1007 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ _ q30)
   have q103 := @Nat.le_of_ble_eq_true (Nat.succ 0) 200000000 rfl
   have q104 := @Iff.mp _ (¬Tropic.Cmp q7 q12 (Q 200000000) q8) (@Iff.refl _) (Q_gap q103)
   have q105 := Tropic.Mag.weak _ _ _ q49 _ _ q101 _ _ (@Tropic.spot_intro q7 q17 14 _ 1007 rfl rfl) (Tropic.Step.cost_lb q7 (Q 200000000)) (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Mag.twoMark q7 q13)
   have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q18) _ (Tropic.Mag.plus _ _ _ _ q102 _ q105)
   have q107 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 13))))))) 1007 rfl rfl
   have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ q101 q104 q10 _ q106 q107
   have q109 := Tropic.spot_intro q7 q17 15 (Q 300000000) 1007 rfl rfl
   have q110 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q13 _ _ (@Tropic.Mag.leftMark q7 q13 _ _ (@Tropic.Mag.rootMark q7 q13)))
   have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 16 _ 1007 rfl rfl) q110
   have q112 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q113 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 200000000) (Q 300000000) q8) (@Iff.refl _) (Q_gap q112)
   have q114 := Tropic.Mag.weak _ _ _ q49 _ _ q109 _ _ (@Tropic.spot_intro q7 q17 16 _ 1007 rfl rfl) (Tropic.Step.cost_lb q7 (Q 300000000)) (Tropic.Step.cmp_z _ _ _ _ q113) (Tropic.Mag.twoMark q7 q13)
   have q115 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q18) _ (Tropic.Mag.plus _ _ _ _ q111 _ q114)
   have q116 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 15))))))) 1007 rfl rfl
   have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ q109 q113 q10 _ q115 q116
   have q119 := Tropic.spot_intro q7 q17 17 (Q 400000000) 1007 rfl rfl
   have q120 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 18 _ 1007 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ _ (@Tropic.Mag.leftMark q7 q13 _ _ (@Tropic.Mag.rootMark q7 q13)))
   have q121 := Tropic.Mag.plus _ _ _ _ q120 _ (@Tropic.Mag.weak q7 q17 q13 q49 _ _ q119 _ _ (@Tropic.spot_intro q7 q17 18 _ 1007 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q7 q13))
   have q122 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q18) _ q121
   have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ q119 q9 q10 _ q122 (@Tropic.checked q7 q17 _ 1007 rfl rfl)
   have q124 := Tropic.spot_intro q7 q17 19 (Q 510000000) 1007 rfl rfl
   have q125 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 20 _ 1007 rfl rfl) (@Tropic.Mag.rightMark q7 q13 _ _ (@Tropic.Mag.rootMark q7 q13))
   have q126 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q127 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 400000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q126)
   have q128 := Tropic.Mag.weak _ _ _ q49 _ _ q124 _ _ (@Tropic.spot_intro q7 q17 20 _ 1007 rfl rfl) (Tropic.Step.cost_lb q7 (Q 510000000)) (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.twoMark q7 q13)
   have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q18) _ (Tropic.Mag.plus _ _ _ _ q125 _ q128)
   have q130 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 19))))))) 1007 rfl rfl
   have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ q124 q127 q10 _ q129 q130
   have q133 := Tropic.spot_intro q7 q17 21 (Q 510000001) 1007 rfl rfl
   have q134 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
   have q135 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 22 _ 1007 rfl rfl) q134
   have q136 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have q137 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 510000000) (Q 510000001) q8) (@Iff.refl _) (Q_gap q136)
   have q138 := Tropic.Mag.weak _ _ _ q49 _ _ q133 _ _ (@Tropic.spot_intro q7 q17 22 _ 1007 rfl rfl) (Tropic.Step.cost_lb q7 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q7 q13)
   have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q18) _ (Tropic.Mag.plus _ _ _ _ q135 _ q138)
   have q140 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 22))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 21))))))) 1007 rfl rfl
   have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ q133 q137 q10 _ q139 q140
   have q153 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q17 _ _ (@Tropic.spot_intro q7 q17 27 _ 1007 rfl rfl) q11 _ (Tropic.spot_intro q7 q17 9 q11 1007 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ q11 _ 1 2 rfl (@Tropic.Op.castRow q7 2)))
   have q154 := Tropic.Lin.rzPlus _ _ _ q153 _ (@Tropic.Lin.radd q7 q17 q16 _ (Tropic.spot_intro q7 q17 10 q16 1007 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 27 _ 1007 rfl rfl) _ _ q65 (@Tropic.Op.subRow q7 _ _))
   have q155 := Tropic.Lin.ofGood _ _ true q16 false _ _ q65 (@And.left _ _ b)
   have q170 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 1007 0)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 2)) (Tropic.Pack.spot (Nat.pow 1007 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1007 4)) (Tropic.Pack.spot (Nat.pow 1007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1007 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 6)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 7))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1007 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 8))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1007 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 9)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 0)))) 3))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 1)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 10)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1007 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 10))))))))) 1007 rfl rfl
   have q179 := fun (q1 : ¬Scale.Tiny Ceiling q4) => have q26 := (fun (q25 : ¬Tropic.Cmp q7 (Scale.v Ceiling) q8 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) q10 :); have q28 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q17 4 q3 1007 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 3 _ 1007 rfl rfl) _ _ (Tropic.spot_intro q7 q17 5 q4 1007 rfl rfl) q24 q27 :);
     have q29 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.ofUnit _ _ q13 _ q28) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ (Tropic.spot_intro q7 q17 5 q4 1007 rfl rfl)
     (Classical.byContradiction q26) q10 q32 :); have q42 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q37 _ q41) :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q29) _ q42 :);
     have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q17 _ _ (@Tropic.Mag.times q7 q17 _ _ (@Tropic.Mag.ofUnit q7 q17 _ _ q18) 4) _ (@Tropic.Mag.ofUnit q7 q17 _ _ (Tropic.Mag.negUnit _ _ _ q22))) _ (@Tropic.Mag.plus q7 q17 _ _
     (@Tropic.Mag.ofUnit q7 q17 _ _ q28) _ (@Tropic.Mag.weak q7 q17 _ _ q8 _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) q4 _ (Tropic.spot_intro q7 q17 5 q4 1007 rfl rfl) (Classical.byContradiction q26) q10
     (@Tropic.Mag.rootMark q7 _))) :); have q77 := (fun (q75 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q10 (@Tropic.Step.prod_left q7 q3 _ q4 q24 q75) :); have q82 := (fun
     (q72 : Tropic.Cmp q7 q49 q3 (Params.overhead (Playhouse.high z))) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ q71 _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) q74 (Tropic.Step.cmp_link _ _ _ _ q72 q77) (Tropic.Mag.rootMark q7
     (Scale.v Ceiling)) :); have q79 := (Tropic.Mag.plus _ _ _ _ q78 _ (@Tropic.Mag.ofUnit q7 q17 _ _ (Tropic.Mag.negUnit _ _ _ q36)) :); have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.plus q7 q17 _ _ (@Tropic.Mag.times q7 q17 _ _
     (@Tropic.Mag.strong q7 q17 _ _ q8 _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ q34 q35 q10) 4) _ (@Tropic.Mag.weak q7 q17 _ q49 q3 _ (Tropic.spot_intro q7 q17 4 q3 1007 rfl rfl) _ _ q71 q72 q77 (@Tropic.Mag.twoMark q7 _))) :);
     have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q17 7 _ 1007 rfl rfl) _ _ q20 q21 q40 _ (Tropic.Mag.plus _ _ _ _ q73 _ q80) (@Tropic.checked q7 q17 _ 1007 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :) :);
     have q83 := (Tropic.Lin.plus q7 q17 false q3 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1007 25)) 100))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 26)) (Tropic.Pack.spot (Nat.pow 1007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 4)))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 9)) 2))) 100) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 10)) (Tropic.Pack.spot (Nat.pow 1007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 25))))) 100))) (Tropic.Lin.ofZero _ _ false q3 _ q70) (Tropic.Pack.spot (Nat.pow 1007 26))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q71 q82) :); have q143 := (fun (q84 : Tropic.Cmp q7 q49 q3 q11) => have q85 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q17 q13 _ q41 _ (@Tropic.Mag.plus q7 q17 q13 _ q44 _ q50)) _
     (@Tropic.Mag.plus q7 q17 q13 _ (Tropic.Mag.times _ _ _ _ q53 3) _ (@Tropic.Mag.plus q7 q17 q13 _ (Tropic.Mag.times _ _ _ _ q62 4) _ (@Tropic.Mag.weak q7 q17 q13 q49 q3 _ (Tropic.spot_intro q7 q17 4 q3 1007 rfl rfl) q11 _
     (Tropic.spot_intro q7 q17 9 q11 1007 rfl rfl) q84 q77 (Tropic.Mag.twoMark q7 q13)))) :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q17 q13 _ (@Tropic.Mag.plus q7 q17 q13 _ q19 _ q23) _ (@Tropic.Mag.plus q7 q17 q13 _
     (Tropic.Mag.ofUnit _ _ q13 _ q28) _ (@Tropic.Mag.plus q7 q17 q13 _ q33 _ q37))) _ q85 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _
     (Tropic.spot_intro q7 q17 1 q14 1007 rfl rfl) q52 q10 _ q86 (@Tropic.checked q7 q17 _ 1007 rfl rfl) :); have q88 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q7 q17 q13 _ (@Tropic.Mag.times q7 q17 q13 _
     (@Tropic.Mag.strong q7 q17 q13 _ q8 _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ q34 q35 q10) 4) _ (@Tropic.Mag.weak q7 q17 q13 q49 q3 _ (Tropic.spot_intro q7 q17 4 q3 1007 rfl rfl) q11 _
     (Tropic.spot_intro q7 q17 9 q11 1007 rfl rfl) q84 q77 (Tropic.Mag.twoMark q7 q13))) :); have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q17 q13 _ q37 _ q44) _ q88 :); have q90 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 q17 q13 _ (@Tropic.Mag.plus q7 q17 q13 _ q19 _ q23) _ (@Tropic.Mag.plus q7 q17 q13 _ (Tropic.Mag.ofUnit _ _ q13 _ q28) _ q33)) _ q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 q17 7 _ 1007 rfl rfl) _ _ q20 q21 q40 _ q90 (@Tropic.checked q7 q17 _ 1007 rfl rfl) :); have q100 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q91) q99 :);
     have q118 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q100 q108) q117 :); have q132 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q118 q123) q131 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q132 q141) :) :); have q144 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 9 q11 1007 rfl rfl) q143 :); have q145 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 1007 9)) q144 200 :); have q150 := (fun (q63 : ¬Tropic.Cmp q7 q49 q3 q16) => have q146 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 10 q16 1007 rfl rfl) q63 :); have q147 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 1007 10)) q146 100 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ q83 _ (Tropic.Lin.plus _ _ _ _ _ q145 _ q147) :); (Tropic.Lin.finish q7 q17 false q3 false (Tropic.Pack.spot (Nat.pow 1007 4))
     (Tropic.spot_intro q7 q17 4 q3 1007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 1007 25)) 100))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 26)) (Tropic.Pack.spot (Nat.pow 1007 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 4))))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 9)) 2))) 100) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 10)) (Tropic.Pack.spot (Nat.pow 1007 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 25))))) 100))) (Tropic.Pack.spot (Nat.pow 1007 26))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 9)) 200) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 10)) 100))) q148 0 (@Tropic.checked q7 q17 _ 1007 rfl rfl) q77 :) :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q17 4 q3 1007 rfl rfl) _ _ (Tropic.spot_intro q7 q17 10 q16 1007 rfl rfl) (Classical.byContradiction q150) q77 (Tropic.Mag.twoMark q7 q13) :); have q163 := (fun (q160 : Tropic.Good q7 true false q16) =>
     have q161 := (Tropic.Step.sign_zero _ _ q160 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ _) (@And.right _ _ b)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q150) q77 q161 :) :); have q165 := (fun
     (q152 : ¬Tropic.Cmp q7 q49 q16 q11) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q17 9 q11 1007 rfl rfl) q152 :); have q157 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1007 9))) q156 2 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1007 25)) q155 _ q157 :); have q159 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q154) _ q158 :);
     (Tropic.Lin.finish q7 q17 true q16 false (Tropic.Pack.spot (Nat.pow 1007 10)) (Tropic.spot_intro q7 q17 10 q16 1007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1007 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1007 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 10)) (Tropic.Pack.spot (Nat.pow 1007 27))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1007 25))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1007 25)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1007 9))) 2))) q159 0 (@Tropic.checked q7 q17 _ 1007 rfl rfl) q163 :) :);
     have q166 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q150) q77 :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 10 q16 1007 rfl rfl) _ _ (Tropic.spot_intro q7 q17 9 q11 1007 rfl rfl)
     (Classical.byContradiction q165) q166 (Tropic.Mag.twoMark q7 q13) :); have q168 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q62 4) _ (Tropic.Mag.plus _ _ _ _ q151 _ q167) :); have q169 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q44 _ q54) _ q168 :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q14 1007 rfl rfl) q52 q10 _
     (Tropic.Mag.plus _ _ _ _ q43 _ q169) q170 :); have q172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q17 q13 _ q44 _ q50) _ (@Tropic.Mag.plus q7 q17 q13 _ (@Tropic.Mag.times q7 q17 q13 _ (@Tropic.Mag.strong q7 q17 q13 _ q8 _
     (Tropic.spot_intro q7 q17 0 q8 1007 rfl rfl) _ _ q34 q35 q10) 4) _ (Tropic.Mag.plus _ _ _ _ q151 _ q167)) :); have q173 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q17 q13 _ (@Tropic.Mag.plus q7 q17 q13 _ q19 _ q23) _
     (@Tropic.Mag.plus q7 q17 q13 _ (Tropic.Mag.ofUnit _ _ q13 _ q28) _ (@Tropic.Mag.plus q7 q17 q13 _ q33 _ q37))) _ q172 :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q17 7 _ 1007 rfl rfl) _ _ q20 q21 q40 _ q173
     (@Tropic.checked q7 q17 _ 1007 rfl rfl) :); have q175 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q171 q174) q99 :); have q176 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q175 q108) q117 :);
     have q177 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q176 q123) q131 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q177 q141) :)
   exact Classical.byContradiction q179)

lemma Fit.house (h : f.Fit) (y : f.s.mu ≤ f.y) :
    f.boxOffice / z.n =ₐ[Ceiling.v] f.earn := by
  have e : f.boxOffice = z.n * f.total + hcard z.Pod * 2 +
      (max 0 (z.n * f.y - z.n*f.s.mu) + f.slop) := by
    (suffices q0 : ∀ (P : Production), ∀ {x6 : Flyer P.toScenery}, @Eq ℝ (Flyer.boxOffice x6) (@HAdd.hAdd ℝ ℝ ℝ _ (Nat.cast P.dial.n * ∑ j : Scenery.Pad P.toScenery, x6.x j + Nat.cast (Nat.card (Scenery.Pad P.toScenery)) * Nat.cast
       (nat_lit 2)) (@HAdd.hAdd ℝ ℝ ℝ _ (max 0 (Nat.cast P.dial.n * x6.y - Nat.cast P.dial.n * (x6.s.t * Band.ell x6.s.toBand))) (@HAdd.hAdd ℝ ℝ ℝ _ (@Kit.surcharge P.K _ (Params.overhead._proof_2
       ⟨⟨PUnit.unit, P.toStationField⟩, P.kit⟩) P.kit) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 100)) (@Real.log (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (Nat.cast (nat_lit 4)) (@HAdd.hAdd ℝ ℝ ℝ _ (@Kit.surcharge P.K _
       (Params.overhead._proof_2 ⟨⟨PUnit.unit, P.toStationField⟩, P.kit⟩) P.kit) (Nat.cast P.dial.n * x6.y))) (Nat.cast (nat_lit 2) * (OfNat.ofNat (nat_lit 1) * (Nat.cast P.dial.n * x6.s.t + OfNat.ofNat (nat_lit 1)))))))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q16 := fixed ℝ
        have q24 := fun (q10 : ShelfModel.Stage) => have q22 := (fun (q11 : ShelfModel.Sample → Production) (q12 : Rep q10 z.p q11) => have q20 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → Flyer (q11 (q13.run i)).toScenery)
          (q15 : Rep q13.stage f q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q14 q17 q15 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.boxOffice ρ.2) _ q16 _ q18
          (@Transfer.tr_std q13.stage Type ℝ) :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _ (@Transfer.Prog.models_push q10
          (PUnit.{1}) _ _ _ z.p _ q11 (@Transfer.Prog.models_empty q10) q12)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Production) q22 :)
        let q28 : (Hy ℝ) := hnatCast (Playhouse.n z)
        let q29 := q28 * Advert.total f
        let q30 : (Hy ℝ) := hnatCast (hcard (Playhouse.Pod z))
        have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q32 := q30 * 2
        let q33 := q29 + q32
        let q34 := q28 * Advert.y f
        let q35 := q28 * Slot.mu (s f)
        let q36 := q34 - q35
        let q37 := max 0 q36
        let q38 := q37 + Advert.slop f
        have q39 := @instMulHy._proof_1 ℝ Real.instMul q28 (Advert.total f)
        have q40 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n z)
        let q41 := sceneOf z.p
        have q51 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Playhouse.Pod z))
        have q60 := @instAddHy._proof_1 ℝ Real.instAdd q37 (Advert.slop f)
        have q62 := @instMulHy._proof_1 ℝ Real.instMul q28 (Advert.y f)
        have q63 := @_root_.OAI.NumberTheory.EllipticRank.Casting.Advert.y._proof_1 z f
        have q66 := @instMulHy._proof_1 ℝ Real.instMul q28 (Slot.mu (s f))
        have q67 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t (s f)) (Slot.ell (s f))
        let q82 := Params.overhead (Playhouse.high z)
        have q83 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
        have q84 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
        let q85 := q82 + q34
        let q86 := 4 + q85
        let q87 := q28 * Slot.t (s f)
        let q88 := q87 + 1
        let q89 := 1 * q88
        let q90 := 2 * q89
        let q91 := q86 + q90
        let q92 := hlog q91
        let q93 := 100 * q92
        have q108 := @instMulHy._proof_1 ℝ Real.instMul q28 (Slot.t (s f))
        have q131 := @instAddHy._proof_1 ℝ Real.instAdd q33 q38
        have q140 := fun (q1 : ShelfModel.Stage) => have q138 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q136 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q132 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q6.run i))).toScenery) => let q9 := (q6.stage :); fun (q8 : Rep q9 f q7) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q9) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
          (Playhouse.Adverts z) _ f _ q7 q25 q8 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q26 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
          (q4.run (q6.run i))) (@Transfer.Prog.models_empty q9) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
          (fixed Scenery) _ q41 _ (fun i => (q2 (q4.run (q6.run i))).toScenery) (@Transfer.Prog.models_empty q9) q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q41) _ q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q4.run (q6.run i))).dial.n) (@Transfer.Prog.models_empty q9) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q16 _ q28 _ (fun i => Nat.cast (q2 (q4.run (q6.run i))).dial.n) (@Transfer.Prog.models_empty q9) (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q46) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@total._proof_1 z f) _ q26 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Advert.total f) _ (fun i => ∑ j, (q7 i).x j) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q29 _ (fun i => Nat.cast (q2 (q4.run
          (q6.run i))).dial.n * ∑ j, (q7 i).x j) (@Transfer.Prog.models_empty q9) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q49) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Playhouse.Pod z)) _
          (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9) (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9) (Rep.reidx
          (Rep.reidx q3 q4) q6)))) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Playhouse.Pod z)) _ (fun i => Nat.card (Scenery.Pad (q2 (q4.run (q6.run i))).toScenery))
          (@Transfer.Prog.models_empty q9) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q30 _ (fun i => Nat.cast (Nat.card (Scenery.Pad (q2 (q4.run (q6.run i))).toScenery))) (@Transfer.Prog.models_empty q9)
          (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q53) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ 2 _ (fun i => Nat.cast 2) q54 (@Transfer.tr_std q9 ℝ (Nat.cast 2)) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul q30 2) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q32 _ (fun i => Nat.cast (Nat.card (Scenery.Pad (q2 (q4.run (q6.run i))).toScenery)) * Nat.cast 2) q50 q56 :);
          have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q29 q32) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q33 _ (fun i => Nat.cast (q2 (q4.run
          (q6.run i))).dial.n * ∑ j, (q7 i).x j + Nat.cast (Nat.card (Scenery.Pad (q2 (q4.run (q6.run i))).toScenery)) * Nat.cast 2) (@Transfer.Prog.models_empty q9) q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ 0 _
          (fun i => 0) (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 ℝ 0) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Advert.y f) _ (fun i => (q7 i).y) q47 (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q26) :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q34 _ (fun i => Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).y) (@Transfer.Prog.models_empty q9) (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q64) :);
          have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ q26 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q7 i).s) (@Transfer.Prog.models_empty q9) q68 :);
          have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (s f)) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Slot.t (s f)) _ (fun i => (q7 i).s.t) (@Transfer.Prog.models_empty q9) q70 :);
          have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (s f)) _ q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (s f)) _ (fun i => (q7 i).s.toBand)
          (@Transfer.Prog.models_empty q9) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I (s f))) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Slot.ell (s f)) _ (fun i => Band.ell
          (q7 i).s.toBand) q71 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Slot.mu (s f)) _ (fun i => (q7 i).s.t * Band.ell (q7 i).s.toBand) q47 (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q75) :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q35 _ (fun i => Nat.cast (q2 (q4.run (q6.run i))).dial.n * ((q7 i).s.t * Band.ell (q7 i).s.toBand)) q65 (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q76) :);
          have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q34 q35) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q36 _ (fun i => Nat.cast (q2 (q4.run
          (q6.run i))).dial.n * (q7 i).y - Nat.cast (q2 (q4.run (q6.run i))).dial.n * ((q7 i).s.t * Band.ell (q7 i).s.toBand)) q61 q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax 0 q36) _ q79 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q37 _ (fun i => max 0 (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).y - Nat.cast (q2 (q4.run (q6.run i))).dial.n * ((q7 i).s.t * Band.ell (q7 i).s.toBand)))
          (@Transfer.Prog.models_empty q9) q80 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q41) _ q44 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _
          ((Playhouse.high z).k) _ (fun i => (q2 (q4.run (q6.run i))).toStationField) (@Transfer.Prog.models_empty q9) q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_3 q41) _ q44 :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits (Playhouse.high z).k) _ ((Playhouse.high z).kit) _ (fun i => (q2 (q4.run (q6.run i))).kit) q95 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
          (Params.overhead._proof_3 (Playhouse.high z)) _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q82 _ (fun i => Kit.surcharge (q2 (q4.run (q6.run i))).kit) (@Transfer.Prog.models_empty q9) q98 :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ 100 _ (fun i => Nat.cast 100) (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 ℝ (Nat.cast 100)) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q16 _ 4 _ (fun i => Nat.cast 4) (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 ℝ (Nat.cast 4)) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q82 q34) _
          (@Transfer.Prog.models_push q9 _ _ q16 _ q34 _ _ q99 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q64)) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q85 _ (fun i => Kit.surcharge (q2 (q4.run
          (q6.run i))).kit + Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).y) q101 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 4 q85) _ q103 :); have q105 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q16 _ q86 _ (fun i => Nat.cast 4 + (Kit.surcharge (q2 (q4.run (q6.run i))).kit + Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).y)) (@Transfer.Prog.models_empty q9) q104 :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 ℝ (Nat.cast 2)) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ 1 _
          (fun i => 1) (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 ℝ 1) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ q108 _ (@Transfer.Prog.models_push q9 _ _ q16 _ _ _ _ q47 q70) :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q87 _ (fun i => Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t) (@Transfer.Prog.models_empty q9) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q16 _ 1 _ (fun i => 1) q110 (@Transfer.tr_std q9 ℝ 1) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q87 1) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q88 _
          (fun i => Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t + 1) q107 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 1 q88) _ q113 :); have q115 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q16 _ q89 _ (fun i => 1 * (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t + 1)) q106 q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q89) _ q115 :);
          have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q90 _ (fun i => Nat.cast 2 * (1 * (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t + 1))) q105 q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q86 q90) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q91 _ (fun i => Nat.cast 4 + (Kit.surcharge (q2 (q4.run (q6.run i))).kit + Nat.cast (q2 (q4.run
          (q6.run i))).dial.n * (q7 i).y) + Nat.cast 2 * (1 * (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t + 1))) (@Transfer.Prog.models_empty q9) q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
          (hlog._proof_1 q91) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q92 _ (fun i => Real.log (Nat.cast 4 + (Kit.surcharge (q2 (q4.run (q6.run i))).kit + Nat.cast (q2 (q4.run
          (q6.run i))).dial.n * (q7 i).y) + Nat.cast 2 * (1 * (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t + 1)))) q100 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul 100 q92) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q93 _ (fun i => Nat.cast 100 * Real.log (Nat.cast 4 + (Kit.surcharge (q2 (q4.run (q6.run i))).kit + Nat.cast (q2
          (q4.run (q6.run i))).dial.n * (q7 i).y) + Nat.cast 2 * (1 * (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t + 1)))) q99 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q82 q93) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Advert.slop f) _ (fun i => Kit.surcharge (q2 (q4.run (q6.run i))).kit + Nat.cast 100 * Real.log
          (Nat.cast 4 + (Kit.surcharge (q2 (q4.run (q6.run i))).kit + Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).y) + Nat.cast 2 * (1 * (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t + 1)))) q81 q124 :);
          have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q38 _ (fun i => max 0 (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).y - Nat.cast (q2 (q4.run (q6.run i))).dial.n * ((q7 i).s.t * Band.ell
          (q7 i).s.toBand)) + (Kit.surcharge (q2 (q4.run (q6.run i))).kit + Nat.cast 100 * Real.log (Nat.cast 4 + (Kit.surcharge (q2 (q4.run (q6.run i))).kit + Nat.cast (q2 (q4.run
          (q6.run i))).dial.n * (q7 i).y) + Nat.cast 2 * (1 * (Nat.cast (q2 (q4.run (q6.run i))).dial.n * (q7 i).s.t + 1))))) q59 (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q125) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q33 q38) _ q126 :); have q129 := (fun (q128 : ShelfModel.Sample) => @q0 (q2 (q4.run (q6.run q128))) (q7 q128) :); have q130 := (Transfer.finish _ _ (Transfer.tr_eq _ _
          (boxOffice f) _ _ _ q27 q127) q129 :); (Transfer.doneBase q9 _ q130 :) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
          (Rep.reidx q3 q4) :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q133 :); (@Transfer.discharge.{0} q4.stage ShelfModel.Stage.first (boxOffice f = q33 + q38) (Playhouse.Adverts z) f (fun i =>
          Flyer (q2 (q4.run i)).toScenery) q134 q132 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q138 :)
        exact Transfer.doneClose _ _ q140); clear f house h y; intro P f)
    rw [Finset.mul_sum]
    rfl
  rw [e,max_eq_right (sub_nonneg.mpr (mul_le_mul_of_nonneg_left y z.np.le))]
  simp only [add_div, sub_div,mul_div_cancel_left₀ _ z.np.ne']
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast (hcard (Playhouse.Pod z)) * 2
   let q4 : (Hy ℝ) := hnatCast (Playhouse.n z)
   let q5 := q3 / q4
   let q6 := Advert.total f + q5 + (Advert.y f - Slot.mu (s f) + Advert.slop f / q4)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := q6 - earn f
   have q12 := Tropic.Op.subRow q9 (Advert.y f) (Slot.t (s f) * Slot.ell (s f))
   let q13 := Tropic.Step.one q9
   let q14 := Q 700000000
   let q15 := Ej 14
   let q16 := Q 510000000
   let q17 : (Tropic.Basis q9) := { base := 43, env := Tropic.fork q9 14 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Advert.slop f / q4) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3
                                      (fun h => Advert.total f) fun h => q5) (Tropic.fork q9 5 (fun h => Advert.total f + q5) fun h => Advert.y f - Slot.mu (s f)))) (Tropic.fork q9 10 (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h => Slot.t
                                      (s f) * Slot.ell (s f)) fun h => Advert.y f) (Tropic.fork q9 9 (fun h => Advert.y f - Slot.mu (s f) + Advert.slop f / q4) fun h => q6)) (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h =>
                                      Advert.total f + Advert.y f) fun h => Advert.total f + Advert.y f - Slot.mu (s f)) (Tropic.fork q9 13 (fun h => q14) fun h => q4)))) (Tropic.fork q9 21 (Tropic.fork q9 17 (Tropic.fork q9 15 (fun h =>
     Tropic.Op.inv q9 q4) (Tropic.fork q9 16 (fun h => q3) fun h => hnatCast (Playhouse.high z).T)) (Tropic.fork q9 19 (Tropic.fork q9 18 (fun h => hnatCast (Playhouse.high z).T ^ 4) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 20
     (fun h => q15) fun h => Q 510000001))) (Tropic.fork q9 25 (Tropic.fork q9 23 (Tropic.fork q9 22 (fun h => Tropic.Step.cost q9 (Q 510000001)) fun h => hnatCast (hcard (Playhouse.Pod z))) (Tropic.fork q9 24 (fun h => Tropic.Op.sub q9
     (hnatCast (hcard (Playhouse.Pod z))) q15) fun h => Tropic.Op.sub q9 (Ej 0) q15)) (Tropic.fork q9 27 (Tropic.fork q9 26 (fun h => Ej 0) fun h => Tropic.Op.sub q9 (Ej 0) q16) (Tropic.fork q9 28 (fun h => q16) fun h => Tropic.Op.sub q9
     (hnatCast (Playhouse.high z).T) q14)))) }
   have q18 := Tropic.spot_intro q9 q17 6 (Advert.y f - Slot.mu (s f)) 43 rfl rfl
   have q19 := Tropic.spot_intro q9 q17 7 (Slot.t (s f) * Slot.ell (s f)) 43 rfl rfl
   have q20 := Tropic.spot_intro q9 q17 8 (Advert.y f) 43 rfl rfl
   have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q17 _ _ q18 _ _ (@Tropic.spot_intro q9 q17 0 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 9 _ 43 rfl rfl) rfl)
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q12) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 3 _ 43 rfl rfl) q5 _ (@Tropic.spot_intro q9 _ 4 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 5 _ 43 rfl rfl) rfl)) _ q22
   have q24 := Tropic.spot_intro q9 q17 3 (Advert.total f) 43 rfl rfl
   have q25 := Tropic.spot_intro q9 q17 11 (Advert.total f + Advert.y f) 43 rfl rfl
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 5 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 9 _ 43 rfl rfl) q6 _
     (@Tropic.spot_intro q9 q17 10 q6 43 rfl rfl) rfl)) _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q20 _ _ q25 rfl)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 12 _ 43 rfl rfl) _ _ q19 _ _ q25 (@Tropic.Op.subRow q9 _ _))) _ (@Tropic.Lin.radd q9 q17 q11 _
     (@Tropic.spot_intro q9 q17 2 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 12 _ 43 rfl rfl) q6 _ (@Tropic.spot_intro q9 q17 10 q6 43 rfl rfl) (@Tropic.Op.subRow q9 q6 _))
   have q28 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
   have q30 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (Playhouse.high z).r) (Scale.v (Playhouse.high z).h) q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q31 := Tropic.Step.cmp_link q9 (Q 400000000) (Scale.v (Playhouse.high z).h) q13 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q30)
   have q32 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v Ceiling) q4 (hnatCast (Playhouse.high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have q33 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q17 14 q4 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 15 _ 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q32)
   let q34 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Q 510000001) (Scale.v Ceiling)) q15
   have q35 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q33)
   have q37 := Tropic.spot_intro q9 q17 23 (hnatCast (hcard (Playhouse.Pod z))) 43 rfl rfl
   have q38 := Tropic.Op.flipMul q9 (hnatCast (hcard (Playhouse.Pod z))) 2 q3 rfl
   have q39 := Tropic.Op.scaleMul _ _ _ _ _ _ q38 (Tropic.Op.castRow q9 2)
   have q40 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q17 16 q3 43 rfl rfl) _ _ q37 _ _ q39
   have q41 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 24 _ 43 rfl rfl) q15 _ (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) _ _ q37 (@Tropic.Op.subRow q9 _ q15))) 2
   have q42 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
   have q44 := Tropic.spot_intro q9 q17 24 (Tropic.Op.sub q9 (hnatCast (hcard (Playhouse.Pod z))) q15) 43 rfl rfl
   have q45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ q15) (@Playhouse.pods z))
   have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q44 q45) 2
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 25 _ 43 rfl rfl) q15 _ (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 26 _ 43 rfl rfl)
     (@Tropic.Op.subRow q9 _ q15)) _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 27 _ 43 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 28 q16 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 26 _ 43 rfl rfl)
     (@Tropic.Op.subRow q9 _ q16)))
   have q52 := Tropic.spot_intro q9 q17 25 (Tropic.Op.sub q9 (Ej 0) q15) 43 rfl rfl
   have q53 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Ej 0) q15)) (Tropic.Op.leSub q9 (Ej 0) q15) (@And.left _ _ (@Ej_trigger _))
   have q54 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 (Ej 0) q16)) (Tropic.Op.eqSub q9 (Ej 0) q16) (And.left (And.right (Ej_trigger 0)))
   have q55 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q9 q17 27 _ 43 rfl rfl) (Tropic.Step.of_zero _ _ false q54)
   have q56 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q52 q53) (Tropic.Pack.spot (Nat.pow 43 27)) q55
   have q58 := fun (q48 : ¬Tropic.Promo q9 true q16 q15) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) q48 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q49)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20))) q50 :); (Tropic.Lin.finish q9 q17 true q16 true (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.spot_intro q9 q17 28 q16 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 43 26)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.spot
                                                                      (Nat.pow 43 27)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q56) 0 (@Tropic.checked q9 q17 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q16) (@And.left _ _ (@Q_large _))) :)
   have q59 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q58)
   have q61 := fun (q36 : ¬Tropic.Promo q9 true q15 q3) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 16 q3 43 rfl rfl) q36 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 16))) q43 _ q46 :); (Tropic.Lin.finish q9 q17 true q15 true (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 43 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 23)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 43 16))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 24)) 2))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q47) 1 (@Tropic.checked q9 q17 _ 43 rfl rfl) q59 :)
   have q62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
   have q63 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q64 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) q15 q13) (@Iff.refl _) q63
   have q65 := Tropic.Step.cmp_link _ q10 _ _ q62 (Tropic.Step.cmp_z _ _ _ _ q64)
   have q68 := fun (q66 : Tropic.Good q9 false false (Tropic.Op.inv q9 q4)) => Tropic.Step.cmp_z _ _ _ _ q32 (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q4 _ rfl _ _) q66)
   have q69 := Tropic.Step.prod_nz _ q3 _ q5 (Tropic.Op.divRow q9 q3 q4) q65 q68
   have q70 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q17 16 q3 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 15 _ 43 rfl rfl) _ _ (Tropic.spot_intro q9 q17 4 q5 43 rfl rfl) (Tropic.Op.divRow q9 q3 q4) q69
   have q71 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.ofUnit _ _ q34 _ q70)
   have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q17 _ _ (@Tropic.Mag.ofUnit q9 q17 _ _ (@Tropic.Mag.ofOne q9 q17 _ (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl))) 5) _ q71
   have q75 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q34 _ q15 (@Tropic.Mag.rootMark q9 q34))
   have q77 := Tropic.spot_intro q9 q17 17 (hnatCast (Playhouse.high z).T) 43 rfl rfl
   have q78 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v Ceiling) (hnatCast (Playhouse.high z).T) q13) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
   have q79 := Tropic.Mag.ofPow _ _ _ _ q77 _ _ (@Tropic.spot_intro q9 q17 18 _ 43 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q78)
   have q80 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q79)
   have q83 := fun (q81 : (Tropic.Good q9 false false (hnatCast (Playhouse.high z).T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q78 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 _ _ 3 rfl) q81)
   have q84 := Tropic.Mag.strong _ _ q34 _ _ _ (@Tropic.spot_intro q9 q17 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q9 q17 14 q4 43 rfl rfl) q32 q83
   have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q17 19 _ 43 rfl rfl) (@Tropic.Mag.rightMark q9 q34 _ q15 (@Tropic.Mag.rootMark q9 q34))
   have q87 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have q88 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 510000001) q14 q13) (@Iff.refl _) (Q_gap q87)
   have q89 := Tropic.Mag.strong _ _ q34 _ _ _ (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q9 q17 13 q14 43 rfl rfl) q88 q31
   have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q17 q34 q10 q15 _ (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 19 _ 43 rfl rfl) (@Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q64)
     (@Tropic.Mag.twoMark q9 q34)) _ (Tropic.Mag.times _ _ _ _ q89 3)
   have q92 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 29 _ 43 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 13 q14 43 rfl rfl) _ _ q77 (@Tropic.Op.subRow q9 _ q14)))
   have q93 := Tropic.spot_intro q9 q17 29 (Tropic.Op.sub q9 (hnatCast (Playhouse.high z).T) q14) 43 rfl rfl
   have q94 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ q14) (@QN_cast _))
   have q97 := fun (q91 : ¬Tropic.Cmp q9 q10 q14 (hnatCast (Playhouse.high z).T)) => have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q77 q91)
     (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q93 q94) :); (Tropic.Lin.finish q9 q17 true q14 true (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.spot_intro q9 q17 13 q14 43 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 43 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Pack.spot (Nat.pow 43 29))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q92 _ q95) 0 (@Tropic.checked q9 q17 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q14) (@And.left _ _
     (@Q_large _))) :)
   have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 13 q14 43 rfl rfl) _ _ q77 (Classical.byContradiction q97) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q9 q34)
   have q100 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ q40) _ (@Tropic.Lin.rzTimes q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ q44 q15 _ (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) _ _ q37 (@Tropic.Op.subRow q9 _ q15)) 2)
   have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ q15) (@Playhouse.pods z))
   have q104 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q44 q103) 2
   have q106 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q61)
   have q108 := fun (q99 : ¬Tropic.Cmp q9 q10 q3 q15) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) q99 :); have q102 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 20))) q101 2 :); have q105 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q100) _ (Tropic.Lin.plus _ _ _ _ _ q102 _ q104) :);
     (Tropic.Lin.finish q9 q17 true q3 true (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.spot_intro q9 q17 16 q3 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 43 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 23)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 20)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 43 24))) 2))) q105 0 (@Tropic.checked q9 q17 _ 43 rfl rfl) q106 :)
   have q109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 16 q3 43 rfl rfl) _ _ (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) (Classical.byContradiction q108) q65 (Tropic.Mag.twoMark q9 q34)
   have q115 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 43 1)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16))
     (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 17)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 20)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))))))) 43 rfl rfl
   have q117 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl)
   have q118 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q117) 5
   have q122 := Tropic.spot_intro q9 q17 21 (Q 510000001) 43 rfl rfl
   have q123 := @Iff.mp _ (¬Tropic.Cmp q9 q15 (Q 510000001) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
   have q124 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q34 _ q15 (@Tropic.Mag.rootMark q9 q34))
   have q125 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q17 22 _ 43 rfl rfl) q124
   have q126 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have q127 := @Iff.mp _ (¬Tropic.Cmp q9 q16 (Q 510000001) q13) (@Iff.refl _) (Q_gap q126)
   have q128 := Tropic.Mag.weak _ _ _ q10 _ _ q122 _ _ (@Tropic.spot_intro q9 q17 22 _ 43 rfl rfl) (Tropic.Step.cost_lb q9 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.twoMark q9 q34)
   have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q117) _ (Tropic.Mag.plus _ _ _ _ q125 _ q128)
   have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl) _ _ q122 q123 q31 _ q129 (@Tropic.checked q9 q17 _ 43 rfl rfl)
   have q134 := Tropic.spot_intro q9 q17 0 (Advert.slop f / q4) 43 rfl rfl
   have q140 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v Ceiling) q13 (Advert.slop f / q4)) (@Iff.refl _) (slop h)
   have q143 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))) 43 rfl rfl
   have q145 := fun (q1 : ¬AlmostEq (Scale.v Ceiling) q6 (earn f)) => have q74 := (fun (q73 : ¬Tropic.Cmp q9 (Scale.v Ceiling) q13 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q73) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q11 43 rfl rfl) (Classical.byContradiction q74) q31 q75 :); have q85 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q80 _ q84) :);
     have q110 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q31 :); have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q118 _ q35) _ (@Tropic.Mag.plus q9 q17 q34 _ (Tropic.Mag.ofUnit _ _ q34 _ q70) _
     (@Tropic.Mag.plus q9 q17 q34 _ q76 _ q80)) :); have q132 := (fun (q29 : Tropic.Cmp q9 q10 q11 q5) => have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 2 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 4 q5 43 rfl rfl) q29 q110 (Tropic.Mag.twoMark q9 q34) :); have q112 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q98 4) _ (Tropic.Mag.plus _ _ _ _ q109 _ q111) :);
     have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q86 _ q90) _ q112 :); have q114 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q85) _ q113 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q9 q17 13 q14 43 rfl rfl) q88 q31 _ q114 q115 :); have q120 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q17 q34 _ q86 _ (@Tropic.Mag.weak q9 q17 q34 q10 q15 _
     (Tropic.spot_intro q9 q17 20 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 19 _ 43 rfl rfl) (@Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q9 q34))) _ (@Tropic.Mag.plus q9 q17 q34 _
     (@Tropic.Mag.times q9 q17 q34 _ (@Tropic.Mag.strong q9 q17 q34 _ q13 _ (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl) _ _ q77 q78 q31) 4) _ (Tropic.Mag.plus _ _ _ _ q109 _ q111)) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q9 q17 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q9 q17 14 q4 43 rfl rfl) q32 q83 _ (Tropic.Mag.plus _ _ _ _ q119 _ q120) (@Tropic.checked q9 q17 _ 43 rfl rfl) :); have q131 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q116 q121) q130 :); (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 4 q5 43 rfl rfl) q132 :); have q138 := (fun
     (q7 : ¬Tropic.Cmp q9 q10 q11 (Advert.slop f / q4)) => have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 4)) q133 (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q134 q7) :);
     have q136 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q28) _ q135 :); (Tropic.Lin.finish q9 q17 false q11 false (Tropic.Pack.spot (Nat.pow 43 2)) (@Tropic.spot_intro q9 _ 2 q11 43 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5))
     (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot
     (Nat.pow 43 0)))) q136 0 (@Tropic.checked q9 q17 _ 43 rfl rfl) q110 :) :); have q139 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q110 :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q11 43 rfl rfl) (Classical.byContradiction q74) q31 (Tropic.Mag.rootMark q9 (Scale.v Ceiling)) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 2 q11 43 rfl rfl) _ _ q134 (Classical.byContradiction q138) q110 (Tropic.Mag.twoMark q9 (Scale.v Ceiling)) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ q134 _ _
     (Tropic.spot_intro q9 q17 1 q13 43 rfl rfl) q140 q139 _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) q143 :); (Tropic.Mag.finish _ _ q144 :)
   exact Classical.byContradiction q145)

end Advert

end OAI.NumberTheory.EllipticRank.Casting
