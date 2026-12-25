-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Provisions
public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Retail
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096

abbrev Ceiling := View.high.level

namespace Playhouse
variable (z : Playhouse)

/-- Working hypotheses for supply and most semantics arguments. -/
class OffBook : Prop where
  pitch : Pitch.On (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => (delta% ρ.2).dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
    (fixed Gate.Dial) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q4 (@Transfer.tr_std q1 Type Gate.Dial) :); (Transfer.doneBase q1 _ q5 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                        exact Transfer.doneClose _ _ q8)))
  score : (@Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => @Score ((Scenery.theater (delta% ρ.2).toScenery).K) _ (((fun hpb0 => (by
              (set_option backward.isDefEq.respectTransparency false in
               exact Gate.Theater.num (Scenery.theater hpb0.snd.toScenery)))) : ∀ (ρ : (_ : PUnit.{1}) × Production), NumberField (Scenery.theater (delta% ρ.2).toScenery).K) ρ) ((Scenery.theater (delta% ρ.2).toScenery).scene) (Gate.Theater.P (Scenery.theater (delta% ρ.2).toScenery)) (delta% ρ.2).K0) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)))
  retail : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Program.Retail (delta% ρ.2).toProgram) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)))
  ink : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Production.Inked (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)))

theorem off_book [Spectrum.WAPI] (h : Provisions z.p) (retail : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Program.Retail (delta% ρ.2).toProgram) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty (delta% z.1)))) :
    z.OffBook := by
  refine ⟨h.pitch, ?_, retail, h.ink⟩
  have a := h.privileges
  (suffices q0 : ∀ (P : Production), Scenery.Privileges P.toScenery → Score (Gate.Theater.P (Scenery.theater P.toScenery)) P.K0 from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q14 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q12 := (fun (q6 : Reidx q4.stage) (q7 : ∀ (i : ShelfModel.Sample), Scenery.Privileges (q2 (q4.run (q6.run i))).toScenery) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
        (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => Score (Gate.Theater.P (Scenery.theater ρ.2.toScenery)) ρ.2.K0) _ _ q8 :);
        have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q7 q10)) :); (Transfer.doneBase q6.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ a _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q12 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q14 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q16 :)
      exact Transfer.doneClose _ _ q18); clear a; intro P a); exact a.score

section
variable [z.OffBook]

theorem pitch : Pitch.On (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Gate.Dial) (fun ρ => (delta% ρ.2).dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))
  (fixed Gate.Dial) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q4
                                (@Transfer.tr_std q1 Type Gate.Dial) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                              exact Transfer.doneClose _ _ q8))) := OffBook.pitch
theorem score : (@Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => @Score ((Scenery.theater (delta% ρ.2).toScenery).K) _ (((fun hpb0 => (by
                    (set_option backward.isDefEq.respectTransparency false in
                     exact Gate.Theater.num (Scenery.theater hpb0.snd.toScenery)))) : ∀ (ρ : (_ : PUnit.{1}) × Production), NumberField (Scenery.theater (delta% ρ.2).toScenery).K) ρ) ((Scenery.theater (delta% ρ.2).toScenery).scene) (Gate.Theater.P (Scenery.theater (delta% ρ.2).toScenery)) (delta% ρ.2).K0) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))) := OffBook.score
theorem retail : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Program.Retail (delta% ρ.2).toProgram) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
  (delta% z.1))) := OffBook.retail
theorem ink : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Production.Inked (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))) := OffBook.ink

end

abbrev high := z.raw .high

/- Aliases to decouple view. -/
abbrev k := z.high.k
abbrev kit := z.high.kit
abbrev n := z.high.n
abbrev bar := z.high.bar
abbrev K0 := z.high.K0
abbrev primes := z.high.primes
abbrev Col := z.high.branch

abbrev Pod := (z.showing .high).Pad

instance : HFinite z.Pod := by (suffices q0 : ∀ (P : Production), Finite (Scenery.Pad P.toScenery) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                     (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Pod z) _ (fun i => Scenery.Pad (q2 (q4.run i)).toScenery)
                                     (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage)
                                     (@Rep.reidx q1 _ _ z.p q2 q3 q4))) :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :); have q9 := (fun (q8 : ShelfModel.Sample) => q0 (q2 (q4.run q8)) :);
                                     have q10 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Pod z)) _ q7) q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                     (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q13 :)
                                   exact Transfer.doneClose _ _ q15); intro P); infer_instance

theorem pods : (hcard z.Pod : ℝˢ) = Ej 14 :=
  calc
    _ = ((Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) (fixed ℝ) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.pad) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
              exact Transfer.doneClose _ _ q8)))) := by (suffices q0 : ∀ (P : Production), Eq (α := ℝ) (Nat.cast (Nat.card (Scenery.Pad P.toScenery))) (Nat.cast P.pad) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Pod z))
                                                            have q17 := fun (q10 : ShelfModel.Stage) => have q15 := (fun (q11 : ShelfModel.Sample → Production) (q12 : Rep q10 z.p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Production) (fixed Production) _ z.p _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.pad) _ (fixed ℝ) _ q13
                                                              (@Transfer.tr_std q10 Type ℝ) :); (Transfer.doneBase q10 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Production) q15 :)
                                                            have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q24 := (fun (q4 : Reidx q1)
                                                              (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Pod z) _ (fun i =>
                                                              Scenery.Pad (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                              (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Pod z)) _ q7 :);
                                                              have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Pod z)) _ (fun i => Nat.card (Scenery.Pad (q2 (q4.run i)).toScenery))
                                                              (@Transfer.Prog.models_empty q4.stage) q8 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                                              (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q18 :); have q20 := (Transfer.tr_eq _ _
                                                              (hnatCast (hcard (Pod z))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q9) q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 (q2 (q4.run q21)) :);
                                                              (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q24 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q26 :)
                                                            exact Transfer.doneClose _ _ q28); intro P); rw [Nat.card_fin]
    _ = _ := by rw [← EjN_cast 14, ← z.pad]; (suffices q0 : ∀ (P : Production), Eq (α := ℝ) (Nat.cast P.pad) (Nat.cast P.pad) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                   (fixed Production) _ z.p _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.pad) _ (fixed ℝ) _ q9
                                                   (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
                                                 let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p
                                                 have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Production) (q19 : Rep q17 z.p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                   (fixed Production) _ z.p _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q20
                                                   (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Production) q22 :)
                                                 have q25 := Transfer.doneClose _ _ q24
                                                 let q26 := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => ρ.2.pad) q16 (fixed ℕ) q25
                                                 have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q31 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                                   (q4.run i) = q2 (q4.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                   (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@hnatCast._proof_1 ℝ Real.instNatCast q26) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q26 _ _ (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ q16 _ q25 _
                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4)))) :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q2 (q4.run q28)) :);
                                                   have q30 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ (hnatCast q26) _ _ q15 q27) q29 :); (Transfer.doneBase q4.stage _ q30 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                   (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q33 :)
                                                 exact Transfer.doneClose _ _ q35); intro P); rfl

instance pod_small (v : View) : v.level.Small z.Pod :=
  ⟨inferInstance, by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Hy ℝ) := hnatCast (hcard (Pod z))
                      have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      let q6 := Tropic.Step.one q5
                      have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) (Ej 50) q6) (@Iff.refl _) q3
                      have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                      have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 17 rfl)
                      let q10 := Ej 14
                      have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Ej 17) q6) (@Iff.refl _) q9
                      let q12 := Tropic.Step.cost q5 (Scale.v (EjS 17))
                      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v (EjS 17)) (Tropic.fork q5 3 (fun h => Ej 17)
                                                         fun h => q2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) fun h => q10) (Tropic.fork q5 7 (fun h => 2) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 2
                        (Scale.v (EjS 17))) fun h => Tropic.Op.sub q5 q2 q10))) }
                      have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl)
                      have q16 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q10 (Scale.v (View.level v))) _ (Tropic.Mag.negUnit _ _ _ q15)
                      have q17 := Tropic.spot_intro q5 q14 2 (Scale.v (EjS 17)) 11 rfl rfl
                      have q19 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 7 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) 1 2
                        (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 8 _ 11 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q5 q14 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                      have q20 := Tropic.spot_intro q5 q14 8 (Tropic.Op.sub q5 2 (Scale.v (EjS 17))) 11 rfl rfl
                      have q21 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q5 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                      have q24 := fun (q18 : ¬Tropic.Promo q5 true q6 (Scale.v (EjS 17))) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q18)
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q21) :);
                        (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                           (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
                           (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 1 (@Tropic.checked q5 q14 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                      have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                      let q26 := Tropic.Step.two q5
                      have q27 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (And.left (View.range v)) (Tropic.Step.cmp_link _ q26 _ _ q25 q8) (@Tropic.Mag.rightMark q5 _ q10 _
                        (@Tropic.Mag.rootMark q5 _))
                      have q29 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q15)
                      have q32 := fun (q30 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q30)
                      have q37 := fun (q28 : Tropic.Cmp q5 q26 q12 q6) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) q28 q32
                        (Tropic.Mag.twoMark q5 q10) :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q29 _ q33) (@Tropic.checked q5 q14 _ 11 rfl rfl) :);
                        have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11) q34 :);
                        have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 (Ej 17) 11 rfl rfl) q11 q8 _ q35 (@Tropic.checked q5 q14 _ 11 rfl rfl) :);
                        (Tropic.Mag.finish _ _ q36 :)
                      have q38 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q10 (Scale.v (View.level v)))
                      have q39 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q14 0 q12 11 rfl rfl) _ _ q17 (Tropic.Step.cost_ub _ _ q37) q32 q38
                      have q40 := Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q27 _ q39)
                      have q41 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ q40 (@Tropic.checked q5 q14 _ 11 rfl rfl)
                      have q42 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q11) q41
                      have q43 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                      have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 (Ej 17) 11 rfl rfl) q11 q8 _ q42 q43
                      have q45 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q10 (Scale.v (View.level v))) _ q15
                      have q46 := Tropic.spot_intro q5 q14 5 (Tropic.Step.cost q5 q10) 11 rfl rfl
                      have q47 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q10 (Scale.v (View.level v)))
                      have q48 := Tropic.Mag.marked _ _ _ _ _ q46 (Tropic.Mag.leftMark _ _ _ _ q47)
                      have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                      have q50 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q10 q6) (@Iff.refl _) q49
                      have q51 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q14 6 q10 11 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q50) q38
                      have q54 := Tropic.spot_intro q5 q14 9 (Tropic.Op.sub q5 q2 q10) 11 rfl rfl
                      have q55 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q10) (@pods z))
                      have q70 := fun (q1 : ¬Scale.Mod (View.level v) q2) => have q61 := (fun (q58 : Tropic.Good q5 true true q2) => have q59 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (Pod z))) q58 :); (Tropic.Step.cmp_z q5
                        (Scale.v (View.level v)) q2 q6 q1 q59 :) :); have q63 := (fun (q52 : ¬Tropic.Promo q5 true q2 q10) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 6 q10 11 rfl rfl) q52 :);
                        have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q54 q55) :);
                        have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q2 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 9 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q14 6 q10 11 rfl rfl) q2 _
                        (Tropic.spot_intro q5 q14 4 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q10))) _ q56 :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q14 4 q2 11 rfl rfl)
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) q57 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _
                        (Classical.byContradiction q63) :); have q65 := (Tropic.Step.cmp_z q5 (Scale.v (View.level v)) q2 q6 q1 :); have q66 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q14 4 q2 11 rfl rfl) _ _
                        (Tropic.spot_intro q5 q14 6 q10 11 rfl rfl) q64 q65 q38 :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q45 _ q48) _ (Tropic.Mag.plus _ _ _ _ q51 _ q66) :);
                        have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q2 11 rfl rfl) q1 q8 _ q67 (@Tropic.checked q5 q14 _ 11 rfl rfl) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q68) :)
                      exact Classical.byContradiction q70)⟩

instance pod_small_high : Ceiling.Small z.Pod := z.pod_small .high
instance pod_small_mid : View.mid.level.Small z.Pod := z.pod_small .mid

theorem facts :
    z.bar = StageSize.R.v ∧ (z.n : ℝˢ) = Q 1000000000 ∧
    (hcard z.sound.L : ℝˢ) ≤ Cloud 640000000 ∧
    10^12 ≤ z.K0 ∧ z.K0 ≼ 1 :=
  ⟨z.sound.facts.1,z.sound.facts.2.1,z.sound.facts.2.2.1,z.size.bound_K0⟩

/-- Master supply cap. -/
def master := z.bar^2

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
