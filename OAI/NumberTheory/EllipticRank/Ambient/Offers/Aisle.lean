-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Balcony

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse
variable (z : Playhouse)

lemma unit_par (w) : z.rods * w / z.par = w / z.n := by
  (suffices q0 : ∀ (P : Production) (w : ℝ), Scenery.rods P.toScenery * w / Scenery.par P.toScenery = w / Nat.cast P.dial.n from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (rods z * w) (par z)
      have q17 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv w (hnatCast (n z))
      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q32 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (rods._proof_1 z) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rods z) _ (fun i => Scenery.rods (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q10 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (par._proof_1 z) _ q9 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
        (Rep.reidx q3 q4) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery)
        (@Transfer.Prog.models_empty q4.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n z) _ (fun i => (q2
        (q4.run i)).dial.n) (@Transfer.Prog.models_empty q4.stage) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (n z)) _ q23 :); have q30 := (fun (q6 : ShelfModel.Sample → ℝ)
        (q7 : Rep q4.stage w q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ q6 q11 q7 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (rods z) w) _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rods z * w) _ (fun i => Scenery.rods (q2 (q4.run i)).toScenery * q6 i) (@Transfer.Prog.models_empty q4.stage) q13 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (par z) _ (fun i => Scenery.par (q2 (q4.run i)).toScenery) q14 q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ q6 (@Transfer.Prog.models_empty q4.stage) q7 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (n z)) _ (fun i => Nat.cast (q2 (q4.run i)).dial.n) q18 q24 :); have q26 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q16)
        (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q25) :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 (q4.run q27)) (q6 q27) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℝ) q30 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q34 :)
      exact Transfer.doneClose _ _ q36); clear w; intro P w)
  exact mul_div_mul_left _ _ P.rods_pos.ne'

lemma unit_rent (w) : z.rods * w / z.rent = w / (z.n : ℝˢ)^2 := by
  (suffices q0 : ∀ (P : Production) (w : ℝ), Scenery.rods P.toScenery * w / Scenery.rent P.toScenery = w / Nat.cast P.dial.n ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (rods z * w) (rent z)
      let q17 : (Hy ℝ) := hnatCast (n z)
      have q18 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv w (q17 ^ 2 :)
      have q20 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q17
      have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q35 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (rods._proof_1 z) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rods z) _ (fun i => Scenery.rods (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q10 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (rent._proof_1 z) _ q9 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
        (Rep.reidx q3 q4) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery)
        (@Transfer.Prog.models_empty q4.stage) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n z) _ (fun i => (q2
        (q4.run i)).dial.n) (@Transfer.Prog.models_empty q4.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (n z)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q17 _ (fun i => Nat.cast (q2 (q4.run i)).dial.n) (@Transfer.Prog.models_empty q4.stage) q26 :); have q33 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q4.stage w q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ w _ q6 q11 q7 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (rods z) w) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rods z * w) _ (fun i =>
        Scenery.rods (q2 (q4.run i)).toScenery * q6 i) (@Transfer.Prog.models_empty q4.stage) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rent z) _ (fun i => Scenery.rent (q2 (q4.run i)).toScenery) q14 q15 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ q6 (@Transfer.Prog.models_empty q4.stage) q7 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q17 ^ 2 :) _ ((fun i => Nat.cast (q2
        (q4.run i)).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q27) :); have q29 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q16)
        (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q28) :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 (q4.run q30)) (q6 q30) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℝ) q33 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q37 :)
      exact Transfer.doneClose _ _ q39); clear w; intro P w)
  rw [Scenery.rent,Scenery.par,mul_assoc,pow_two,mul_div_mul_left _ _ P.rods_pos.ne']

lemma rent_pos : 0 < z.rent := by
  have a := z.np
  (suffices q0 : ∀ (P : Production), (@LT.lt ℝ _ 0 (Nat.cast P.dial.n)) → 0 < Scenery.rent P.toScenery from (by
      set_option backward.isDefEq.respectTransparency false in
      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q25 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q7 :); have q9 := (Transfer.Prog.models_push _
        (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n z) _ (fun i => (q2 (q4.run i)).dial.n) (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (n z)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (n z)) _ (fun i => Nat.cast (q2 (q4.run i)).dial.n) q6 q12 :);
        have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q24 := (fun (q15 : Reidx q4.stage) (q16 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q4.run (q15.run i))).dial.n)) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℝ 0) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q4) q15) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (rent._proof_1 z) _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rent z) _ (fun i => Scenery.rent (q2 (q4.run (q15.run i))).toScenery) q17 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :);
        have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 _ (q16 q22)) :); (Transfer.doneBase q15.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ a _ q14 q24 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q27 :)
      exact Transfer.doneClose _ _ q29); clear a; intro P a)
  exact mul_pos (mul_pos P.rods_pos a) a

lemma upper :
    1 ≤ z.bar ∧ StageSize.R.Mod z.bar ∧
    0 ≤ z.high.overhead ∧ Ceiling.Mod z.high.overhead := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Params.overhead (high z)
   let q3 := (high z).toSettings
   let q4 := q3.bar
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q8 := Tropic.Op.sub q6 q7 q4
   let q9 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => q7) (Tropic.fork q6 3 (fun h => Scale.v Ceiling) fun h => Tropic.Step.cost q6
                                     (Scale.v Ceiling)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q2) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R)) (Tropic.fork q6 8 (fun h =>
     Scale.v q3.h) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Tropic.Op.sub q6 q4 (Scale.v StageSize.R)))) }
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q4 9 rfl rfl) _ _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) (Tropic.Op.subRow q6 q7 q4)
   have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q10)
   let q13 := Tropic.Step.two q6
   have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 50) q7) (@Iff.refl _) q14
   have q16 := Tropic.Step.cmp_link q6 (Scale.v (EjS 50)) (Ej 50) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.u) q4 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
   have q20 := fun (q12 : Tropic.Cmp q6 q13 q4 q7) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q9 1 q4 9 rfl rfl) _ _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) q12 (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q6
     (Scale.v q3.u)) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q4 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))) q16 _ q18
     (@Tropic.checked q6 q9 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :)
   have q21 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) q20
   have q25 := Tropic.spot_intro q6 q9 3 (Scale.v Ceiling) 9 rfl rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v Ceiling) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q3)))
   have q27 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.h) (Scale.v Ceiling)) (Scale.v q3.u)) (Scale.v StageSize.R))
   have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q27)
   have q29 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q9 4 _ 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q28)
   have q30 := @Iff.mp _ (¬Tropic.Cmp q6 q13 (Scale.v Ceiling) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q3))
   have q31 := Tropic.spot_intro q6 q9 4 (Tropic.Step.cost q6 (Scale.v Ceiling)) 9 rfl rfl
   have q32 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3.h) (Scale.v Ceiling)) (Scale.v q3.u)) (Scale.v StageSize.R))
   have q33 := Tropic.Mag.weak _ _ _ q13 _ _ q25 _ _ q31 (Tropic.Step.cost_lb q6 (Scale.v Ceiling)) (Tropic.Step.cmp_z _ _ _ _ q30) q32
   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q9 _ _ (@Tropic.Mag.ofOne q6 q9 _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q29 _ q33)
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) _ _ q25 q26 q16 _ q34 (@Tropic.checked q6 q9 _ 9 rfl rfl)
   have q37 := Tropic.spot_intro q6 q9 7 (Scale.v StageSize.R) 9 rfl rfl
   have q38 := Tropic.spot_intro q6 q9 6 (Tropic.Step.cost q6 (Scale.v StageSize.R)) 9 rfl rfl
   have q40 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q4 _) (@And.left _ _ (@facts z)))
   have q41 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q6 q9 10 _ 9 rfl rfl) q40
   have q44 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q45 := @Iff.mp (0 < q4) (¬Tropic.Good q6 true true q4) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q4) q44
   have q47 := fun (q39 : ¬Tropic.Promo q6 true q4 (Scale.v StageSize.R)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q39) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9 10))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q9 _ q4 _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 10 _ 9 rfl rfl) _ _ q37 q4 _
     (Tropic.spot_intro q6 q9 1 q4 9 rfl rfl) (@Tropic.Op.subRow q6 q4 _))) _ q42 :); (Tropic.Lin.finish q6 q9 true q4 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q9 1 q4 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))) q43 0
                                                                                         (@Tropic.checked q6 q9 _ 9 rfl rfl) q45 :)
   have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
   have q49 := Tropic.Step.cmp_link _ q13 _ _ q48 (Tropic.Step.cmp_z _ _ _ _ q17)
   have q50 := Tropic.Mag.weak _ _ _ q13 _ _ q37 _ _ q38 (Tropic.Step.cost_lb q6 (Scale.v StageSize.R)) q49 q32
   have q51 := Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.weak q6 q9 _ q13 q4 _ (Tropic.spot_intro q6 q9 1 q4 9 rfl rfl) _ _ q37 q48 (Tropic.Step.cmp_z _ _ _ _ q17) q32)
   have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q9 _ _ (@Tropic.Mag.ofUnit q6 q9 _ _ (@Tropic.Mag.ofOne q6 q9 _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl))) _ (@Tropic.Mag.marked q6 q9 _ _ _
     (@Tropic.spot_intro q6 q9 6 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q27))) _ q51
   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q4 9 rfl rfl) q17 q16 _ q52 (@Tropic.checked q6 q9 _ 9 rfl rfl)
   have q55 := Tropic.spot_intro q6 q9 8 (Scale.v q3.h) 9 rfl rfl
   have q56 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v StageSize.R) (Scale.v q3.h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
   have q57 := Tropic.Mag.weak _ _ _ q13 _ _ q55 _ _ (@Tropic.spot_intro q6 q9 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q56) q32
   have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q9 _ _ _ (@Tropic.spot_intro q6 q9 9 _ 9 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ q28)) _ q57
   have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q9 _ _ (@Tropic.Mag.ofOne q6 q9 _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl))) _ q58
   have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) _ _ q55 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q16 _ q59 (@Tropic.checked q6 q9 _ 9 rfl rfl)
   have q62 := fun (q24 : ¬Tropic.Cmp q6 (Scale.v Ceiling) q2 q7) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q9 5 q2 9 rfl rfl) q24 q16 _
     (@Tropic.Mag.weak q6 q9 _ _ q2 _ (Tropic.spot_intro q6 q9 5 q2 9 rfl rfl) q7 _ (Tropic.spot_intro q6 q9 2 q7 9 rfl rfl) (@And.right _ _ (@Params.overhead_mod _)) (@Tropic.Step.cmp_z q6 _ q2 q7 q24) (@Tropic.Mag.rightMark q6 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q27))) (@Tropic.checked q6 q9 _ 9 rfl rfl) :); have q54 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q36) q53 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q60) :)
   have q63 := @And.intro _ (Scale.Mod Ceiling q2) (And.left (Params.overhead_mod (high z))) (Classical.byContradiction q62)
   have q64 := And.intro (@And.right _ _ (@Settings.on_r q3)) q63
   have q72 := fun (q1 : ¬(1 ≤ bar z ∧ Scale.Mod StageSize.R (bar z) ∧ 0 ≤ q2 ∧ Scale.Mod Ceiling q2)) => have q66 := (fun (q23 : ¬Tropic.Good q6 true false q8) => have q65 := (@Iff.mpr (1 ≤ bar z) (Tropic.Good q6 true true q8)
     (Tropic.Op.leSub q6 q7 q4) (Tropic.Step.sign_cover _ _ q23) :); (q1 (And.intro q65 q64) :) :); have q68 := (fun (q22 : Tropic.Promo q6 false q4 q8) => Tropic.Step.promo_sign _ _ _ _ q22 (Classical.byContradiction q66) :);
     have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q9 0 q8 9 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q21 (Tropic.Pack.spot (Nat.pow 9 0)) q69 :);
     (Tropic.Lin.finish q6 q9 true q4 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
        (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q70) 0
        (@Tropic.checked q6 q9 _ 9 rfl rfl) q45 :)
   exact Classical.byContradiction q72)

lemma disc : 0 ≤ z.k.rd ∧ StageSize.R.Mod z.k.rd := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Q 200000000
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
   let q8 := Tropic.Step.one q4
   have q9 := Tropic.Step.cmp_link q4 (Scale.v StageSize.U) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
   have q10 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q11 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 300000000) q8) (@Iff.refl _) (Q_gap q10)
   let q12 := Tropic.Step.cost q4 (Scale.v StageSize.U)
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v StageSize.U)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 300000000) fun h =>
     NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.U))) }) 3 (Q 300000000) 11 rfl rfl
   have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v StageSize.U)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 300000000) fun h =>
     NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.U))) }) 1 q8 11 rfl rfl
   have q16 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v StageSize.R))
   have q17 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15 (And.right (QS_cmp 300000000)) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.rightMark _ _ _ _ q16)
   have q18 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v StageSize.U)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 300000000) fun h =>
     NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.U))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
   have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q14 q11 q9 _ q17 q18
   let q24 := Tropic.Step.two q4
   have q27 := fun (q25 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q25)
   have q31 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v StageSize.U)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 300000000) fun h =>
     NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.U))) }) 4 (NF.rd (k z)) 11 rfl rfl
   have q32 := StageLimits.rd (size z)
   have q37 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v StageSize.U)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 300000000) fun h =>
     NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.U))) }) 0 q12 11 rfl rfl
   have q38 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v StageSize.U)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 300000000) fun h =>
     NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.U))) }) 2 (Scale.v StageSize.U) 11 rfl rfl
   have q39 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v StageSize.R))
   have q42 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q8 _ q15 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q43 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v StageSize.U)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 300000000) fun h =>
     NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.U))) }) 6 (Tropic.Op.sub q4 2 (Scale.v StageSize.U)) 11 rfl rfl
   have q44 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v StageSize.U))) (Tropic.Op.leSub q4 2 (Scale.v StageSize.U)) (Scale.two_le (QS 200000000))
   have q47 := fun (q41 : ¬Tropic.Promo q4 true q8 (Scale.v StageSize.U)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q41) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q43 q44) :);
     (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v StageSize.U)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 300000000) fun h => NF.rd
        (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.U))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 1
        (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
   have q49 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q15 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q24 _ _ q48 q9) (@Tropic.Mag.leftMark q4 _ q5 _ q16)
   have q55 := fun (q1 : ¬(0 ≤ NF.rd (k z) ∧ Scale.Mod StageSize.R (NF.rd (k z)))) => have q22 := (fun (q20 : Tropic.Cmp q4 (Scale.v StageSize.R) (NF.rd (k z)) q8) => have q21 := (@And.intro _ (Scale.Mod StageSize.R (NF.rd (k z)))
     (NF.rd_nonneg ((snapshot (sceneOf z.p)).k)) q20 :); (q1 q21 :) :); have q33 := (Tropic.Step.cmp_z _ _ _ _ q22 :); have q36 := (fun (q23 : Tropic.Cmp q4 q24 q12 q8) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 0 q12 11 rfl rfl) _ _ q15 q23 q27 (Tropic.Mag.twoMark q4 (Scale.v StageSize.R)) :); have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _
     (@Tropic.Mag.ofOne q4 _ _ q15))) _ q28 :); have q30 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 11 rfl rfl) _ q29 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
     have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q15 q32 q33 q30 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q22 q9 _ q34 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q35 :) :); have q40 := (Tropic.Mag.weak _ _ _ q24 _ _ q37 _ _ q38 (Tropic.Step.cost_ub _ _ q36) q27 q39 :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _
     (@Tropic.Mag.ofOne q4 _ _ q15))) _ (Tropic.Mag.plus _ _ _ _ q40 _ q49) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 11 rfl rfl) _ q50 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
     have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ q15 q32 q33 q51 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q22 q9 _ q52 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q53) :)
   exact Classical.byContradiction q55)

end Playhouse

namespace Advert
variable {z : Playhouse} (f : Advert z)

def vsum : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fun ρ => ∑ j, Flyer.u (delta% ρ.2) j) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer
  (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (fixed ℝ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                        (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                        (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ∑ j, Flyer.u ρ.2 j) _
                        (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                        (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                      exact Transfer.doneClose _ _ q14))
def vo : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.v (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery)
  (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (fixed ℝ) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run i)).toScenery)
                      (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                      have q8 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.v ρ.2) _ (fixed ℝ) _ q8
                      (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                      (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                    exact Transfer.doneClose _ _ q14))

variable [z.OffBook]

lemma units :
    f.vsum / z.n =ₐ[Ceiling.v] f.total ∧
    f.vo / z.n =ₐ[Ceiling.v] f.y := by
  have p := z.np
  have a : f.vsum / z.n = f.total - hcard z.Pod * (2*z.fold) := by
    (suffices q0 : ∀ (P : Production), (@LT.lt ℝ _ 0 (Nat.cast P.dial.n)) → ∀ (f : Flyer P.toScenery), (∑ j : Scenery.Pad P.toScenery, Flyer.u f j) / Nat.cast P.dial.n = ∑ j : Scenery.Pad P.toScenery, f.x j - Nat.cast (Nat.card
       (Scenery.Pad P.toScenery)) * (Nat.cast (nat_lit 2) * Scenery.fold P.toScenery) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := fixed ℝ
        have q8 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n z)
        have q21 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (vsum f) (hnatCast (Playhouse.n z))
        have q35 := fun (q22 : ShelfModel.Stage) => have q33 := (fun (q23 : ShelfModel.Sample → Production) (q24 : Rep q22 z.p q23) => have q31 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Flyer (q23 (q25.run i)).toScenery)
          (q27 : Rep q25.stage f q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q26 q28 q27 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ∑ j, Flyer.u ρ.2 j) _ q6 _ q29
          (@Transfer.tr_std q25.stage Type ℝ) :); (Transfer.doneBase q25.stage _ q30 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22
          (PUnit.{1}) _ _ _ z.p _ q23 (@Transfer.Prog.models_empty q22) q24)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Production) q33 :)
        let q43 : (Hy ℝ) := hnatCast (hcard (Playhouse.Pod z))
        have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q45 := 2 * Playhouse.fold z
        let q46 := q43 * q45
        have q49 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Playhouse.Pod z))
        have q53 := @instMulHy._proof_1 ℝ Real.instMul 2 (Playhouse.fold z)
        have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q68 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q9 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_5 (sceneOf z.p)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q4.run i)).dial.n) (@Transfer.Prog.models_empty q4.stage) q12 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (Playhouse.n z)) _ (fun i => Nat.cast (q2 (q4.run i)).dial.n) q7 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q13) :); have q15 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q67 := (fun (q16 : Reidx q4.stage) (q17 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q4.run (q16.run i))).dial.n)) => have q65 := (fun (q18 : Reidx q16.stage)
          (q19 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q16.run (q18.run i)))).toScenery) (q20 : Rep q18.stage f q19) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run
          (q16.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q16) q18) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
          (Playhouse.Adverts z) _ f _ q19 q36 q20 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (vsum f) _ (fun i => ∑ j, Flyer.u
          (q19 i) j) (@Transfer.Prog.models_empty q18.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q16) q18)))) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q4.run (q16.run (q18.run i)))).dial.n) (@Transfer.Prog.models_empty q18.stage) q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (Playhouse.n z)) _ (fun i => Nat.cast (q2 (q4.run (q16.run (q18.run i)))).dial.n) q39 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q41) :);
          have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@total._proof_1 z f) _ q37 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (total f) _ (fun i => ∑ j, (q19 i).x j) (@Transfer.Prog.models_empty q18.stage) q47 :);
          have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Playhouse.Pod z)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q16) q18)))) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard
          (Playhouse.Pod z)) _ (fun i => Nat.card (Scenery.Pad (q2 (q4.run (q16.run (q18.run i)))).toScenery)) (@Transfer.Prog.models_empty q18.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q43 _ (fun i =>
          Nat.cast (Nat.card (Scenery.Pad (q2 (q4.run (q16.run (q18.run i)))).toScenery))) (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q51) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q6 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℝ (Nat.cast 2)) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fold._proof_1 z) _ q36 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Playhouse.fold z) _ (fun i => Scenery.fold (q2 (q4.run (q16.run (q18.run i)))).toScenery) q54 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q45 _
          (fun i => Nat.cast 2 * Scenery.fold (q2 (q4.run (q16.run (q18.run i)))).toScenery) q52 (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q56) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul q43 q45) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q46 _ (fun i => Nat.cast (Nat.card (Scenery.Pad (q2 (q4.run (q16.run
          (q18.run i)))).toScenery)) * (Nat.cast 2 * Scenery.fold (q2 (q4.run (q16.run (q18.run i)))).toScenery)) q48 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub (total f) q46) _ q59 :);
          have q61 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q42) q60 :); have q63 := (fun (q62 : ShelfModel.Sample) => q0 _ (q17 (q18.run q62)) (q19 q62) :); (Transfer.doneBase q18.stage _
          (Transfer.finish _ _ q61 q63) :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q16))) q65 :) :); (Transfer.dischargeProof _ _ _ p _ q15 q67 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q68 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q70 :)
        exact Transfer.doneClose _ _ q72); clear f units p; intro P p f)
    rw [Finset.sum_div]
    simp only [Flyer.u,Scenery.raw,mul_div_cancel_left₀ _ p.ne',Finset.sum_sub_distrib]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    congr
  have b : f.vo / z.n = f.y - 2*z.fold := by
    (suffices q0 : ∀ (P : Production), (@LT.lt ℝ _ 0 (Nat.cast P.dial.n)) → ∀ (f : Flyer P.toScenery), Flyer.v f / Nat.cast P.dial.n = f.y - Nat.cast (nat_lit 2) * Scenery.fold P.toScenery from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := fixed ℝ
        have q8 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n z)
        have q21 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (vo f) (hnatCast (Playhouse.n z))
        have q35 := fun (q22 : ShelfModel.Stage) => have q33 := (fun (q23 : ShelfModel.Sample → Production) (q24 : Rep q22 z.p q23) => have q31 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Flyer (q23 (q25.run i)).toScenery)
          (q27 : Rep q25.stage f q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q26 q28 q27 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.v ρ.2) _ q6 _ q29
          (@Transfer.tr_std q25.stage Type ℝ) :); (Transfer.doneBase q25.stage _ q30 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22
          (PUnit.{1}) _ _ _ z.p _ q23 (@Transfer.Prog.models_empty q22) q24)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Production) q33 :)
        have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q44 := @instSubHy._proof_1 ℝ Real.instSub (y f) (2 * Playhouse.fold z)
        have q47 := @instMulHy._proof_1 ℝ Real.instMul 2 (Playhouse.fold z)
        have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q59 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q9 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_5 (sceneOf z.p)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q4.run i)).dial.n) (@Transfer.Prog.models_empty q4.stage) q12 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (Playhouse.n z)) _ (fun i => Nat.cast (q2 (q4.run i)).dial.n) q7 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q13) :); have q15 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q58 := (fun (q16 : Reidx q4.stage) (q17 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q4.run (q16.run i))).dial.n)) => have q56 := (fun (q18 : Reidx q16.stage)
          (q19 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q16.run (q18.run i)))).toScenery) (q20 : Rep q18.stage f q19) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run
          (q16.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q16) q18) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
          (Playhouse.Adverts z) _ f _ q19 q36 q20 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (vo f) _ (fun i => Flyer.v (q19 i))
          (@Transfer.Prog.models_empty q18.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q16) q18)))) :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q4.run (q16.run (q18.run i)))).dial.n) (@Transfer.Prog.models_empty q18.stage) q40 :); have q42 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q6 _ (hnatCast (Playhouse.n z)) _ (fun i => Nat.cast (q2 (q4.run (q16.run (q18.run i)))).dial.n) q39 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q41) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
          (@y._proof_1 z f) _ q37 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (y f) _ (fun i => (q19 i).y) (@Transfer.Prog.models_empty q18.stage) q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _
          (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℝ (Nat.cast 2)) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fold._proof_1 z) _ q36 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Playhouse.fold z) _ (fun i => Scenery.fold (q2 (q4.run (q16.run (q18.run i)))).toScenery) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
          (2 * Playhouse.fold z) _ (fun i => Nat.cast 2 * Scenery.fold (q2 (q4.run (q16.run (q18.run i)))).toScenery) q46 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q50) :); have q52 := (Transfer.tr_eq _ _ _ _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q42) (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q51) :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 _ (q17 (q18.run q53)) (q19 q53) :); (Transfer.doneBase q18.stage _
          (Transfer.finish _ _ q52 q54) :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q16))) q56 :) :); (Transfer.dischargeProof _ _ _ p _ q15 q58 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q59 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q61 :)
        exact Transfer.doneClose _ _ q63); clear f units p a; intro P p f); exact mul_div_cancel_left₀ _ p.ne'
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.v Ceiling
   let q3 : (Hy ℝ) := hnatCast (Playhouse.n z)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.v (Playhouse.high z).h
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Playhouse.high z).r) q6 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q9 := Tropic.Step.cmp_link q5 (Q 400000000) q6 q7 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q10 := Ej 14
   let q11 := Tropic.Mag.join q5 (Ej 50) q10
   let q12 := Ej 75
   let q13 := vsum f / q3 - total f
   let q14 : (Hy ℝ) := hnatCast (hcard (Playhouse.Pod z))
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 := 2 * Playhouse.fold z
   let q17 := q14 * q16
   let q18 := (Playhouse.fader z)⁻¹ ^ 10
   let q19 := Tropic.Op.sub q5 (Ej 0) q12
   let q20 := vo f / q3 - y f
   let q21 := Q 510000000
   let q22 : (Tropic.Basis q5) := { base := 119, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.cost q5 q2) fun h => q7) (Tropic.fork q5 2 (fun h => q2) fun h =>
                                      Scale.v (EjS 50))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q12) fun h => q13) (Tropic.fork q5 6 (fun h => q14) fun h => q16))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => q17)
                                      fun h => Playhouse.fader z) (Tropic.fork q5 10 (fun h => (Playhouse.fader z)⁻¹) fun h => q18)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q10) fun h => q10) (Tropic.fork q5 14
                                      (fun h => q19) (Tropic.fork q5 15 (fun h => q20) fun h => Ej 50))))) (Tropic.fork q5 25 (Tropic.fork q5 20 (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => Tropic.Step.cost q5 (Ej 50)) fun h =>
     Tropic.Op.sub q5 q2 (Scale.v (EjS 50))) (Tropic.fork q5 19 (fun h => total f) fun h => vsum f / q3)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => total f - q17) fun h => Tropic.Op.sub q5 (vsum f / q3) (total f - q17))
     (Tropic.fork q5 23 (fun h => Playhouse.fold z) (Tropic.fork q5 24 (fun h => Tropic.Op.sub q5 (Playhouse.fold z) q18) fun h => Tropic.Op.sub q5 (Playhouse.fader z) q12)))) (Tropic.fork q5 29 (Tropic.fork q5 27 (Tropic.fork q5 26
     (fun h => Tropic.Op.sub q5 (Ej 0) q21) fun h => q21) (Tropic.fork q5 28 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q10)) (Tropic.fork q5 31 (Tropic.fork q5 30 (fun h => Tropic.Op.sub q5 q14 q10) fun h => y f) (Tropic.fork q5 32
     (fun h => vo f / q3) (Tropic.fork q5 33 (fun h => y f - q16) fun h => Tropic.Op.sub q5 (vo f / q3) (y f - q16)))))) }
   have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl)
   have q24 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q23) 11
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 21 _ 119 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 8 q17 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 19 _ 119 rfl rfl)
     (@Tropic.Op.subRow q5 _ q17))) _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 22 _ 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 21 _ 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 20 _ 119 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q13 _ (Tropic.spot_intro q5 q22 5 q13 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 19 _ 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 20 _ 119 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ q27
   have q30 := Tropic.spot_intro q5 q22 22 (Tropic.Op.sub q5 (vsum f / q3) (total f - q17)) 119 rfl rfl
   have q31 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) a)
   let q36 := Tropic.Step.two q5
   have q37 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 30 _ 119 rfl rfl) q10 _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) q14 _
     (@Tropic.spot_intro q5 q22 6 q14 119 rfl rfl) (@Tropic.Op.subRow q5 q14 q10)))
   have q39 := Tropic.spot_intro q5 q22 30 (Tropic.Op.sub q5 q14 q10) 119 rfl rfl
   have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 q10) (@Playhouse.pods z))
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 29 _ 119 rfl rfl) q10 _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 28 _ 119 rfl rfl)
     (@Tropic.Op.subRow q5 _ q10)) _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 26 _ 119 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 27 q21 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 28 _ 119 rfl rfl)
     (@Tropic.Op.subRow q5 _ q21)))
   have q46 := Tropic.spot_intro q5 q22 29 (Tropic.Op.sub q5 (Ej 0) q10) 119 rfl rfl
   have q47 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q10)) (Tropic.Op.leSub q5 (Ej 0) q10) (@And.left _ _ (@Ej_trigger _))
   have q48 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q21)) (Tropic.Op.eqSub q5 (Ej 0) q21) (And.left (And.right (Ej_trigger 0)))
   have q49 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q5 q22 26 _ 119 rfl rfl) (Tropic.Step.of_zero _ _ false q48)
   have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 29))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q46 q47) (Tropic.Pack.spot (Nat.pow 119 26)) q49
   have q52 := fun (q42 : ¬Tropic.Promo q5 true q21 q10) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) q42 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q43)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 13))) q44 :); (Tropic.Lin.finish q5 q22 true q21 true (Tropic.Pack.spot (Nat.pow 119 27)) (Tropic.spot_intro q5 q22 27 q21 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 29)) (Tropic.Pack.spot (Nat.pow 119 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 119 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 26)) (Tropic.Pack.spot (Nat.pow 119 27))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 119 28)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 29)))
                                                                       (Tropic.Pack.spot (Nat.pow 119 26)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q50) 0 (@Tropic.checked q5 q22 _ 119 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q21)
     (@And.left _ _ (@Q_large _))) :)
   have q53 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q52)
   have q55 := fun (q35 : ¬Tropic.Cmp q5 q36 q10 q14) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 6 q14 119 rfl rfl) q35 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 119 6))) q38 (Tropic.Pack.spot (Nat.pow 119 30)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q39 q40) :);
     (Tropic.Lin.finish q5 q22 true q10 true (Tropic.Pack.spot (Nat.pow 119 13)) (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 30))
        (Tropic.Pack.spot (Nat.pow 119 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 6))) (Tropic.Pack.spot (Nat.pow 119 30))))
        (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 0 (@Tropic.checked q5 q22 _ 119 rfl rfl) q53 :)
   have q56 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q57 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q10 q7) (@Iff.refl _) q56
   have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q57)
   have q60 := Tropic.spot_intro q5 q22 23 (Playhouse.fold z) 119 rfl rfl
   have q61 := Tropic.Op.scaleMul q5 2 (Playhouse.fold z) q16 1 2 rfl (Tropic.Op.castRow q5 2)
   have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) _ _ q60 _ _ q61
   have q63 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 24 _ 119 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) _ _ q60 (@Tropic.Op.subRow q5 _ q18))) 2
   have q64 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q63)
   have q66 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather z qi1)))
   have q67 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Playhouse.fold z) q18)) (Tropic.Op.eqSub q5 (Playhouse.fold z) q18) q66
   have q68 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q5 q22 24 _ 119 rfl rfl) (Tropic.Step.of_zero _ _ false q67)
   have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 119 24)) q68 2
   have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 14 q19 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q12 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 28 (Ej 0) 119 rfl rfl) (Tropic.Op.subRow q5 (Ej 0) q12)
   have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 26 _ 119 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 27 q21 119 rfl rfl) _ _
     (@Tropic.spot_intro q5 q22 28 _ 119 rfl rfl) (@Tropic.Op.subRow q5 _ q21))) _ q73
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 25 _ 119 rfl rfl) q12 _ (@Tropic.spot_intro q5 q22 4 q12 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 9 _ 119 rfl rfl)
     (@Tropic.Op.subRow q5 _ q12))) _ q74
   have q76 := Tropic.spot_intro q5 q22 9 (Playhouse.fader z) 119 rfl rfl
   have q78 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q12) (@And.left _ _ (@Playhouse.weather z qi1)))
   have q79 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q5 q22 25 _ 119 rfl rfl) q78
   have q82 := fun (q80 : ¬Tropic.Good q5 true false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q5 true true q21) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q80)
   have q83 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q5 q22 27 q21 119 rfl rfl) (Classical.byContradiction q82)
   have q84 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 119 27)) q83 (Tropic.Pack.spot (Nat.pow 119 26)) (@Tropic.Lin.ofGood q5 q22 _ q19 _ _ _ (@Tropic.spot_intro q5 q22 26 _ 119 rfl rfl) (Tropic.Step.of_zero _ _ false q48))
   have q85 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 119 25)) q79 _ q84
   have q88 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 26 _ 119 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 27 q21 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 28
     (Ej 0) 119 rfl rfl) (@Tropic.Op.subRow q5 _ q21)) _ (@Tropic.Lin.rzNeg q5 q22 _ q73))
   have q90 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q11)
   have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 12 _ 119 rfl rfl) q90
   have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q23) _ q91
   have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
   have q94 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q95 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 400000000) q21 q7) (@Iff.refl _) (Q_gap q94)
   have q96 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q22 27 q21 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) q93 (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q5 q11)
   have q97 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 75 rfl)
   have q98 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 50) q12 q7) (@Iff.refl _) q97
   have q101 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 119 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 27)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 4)))))))) 119 rfl rfl
   have q103 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q11)
   have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 17 _ 119 rfl rfl) q103
   have q105 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 50 rfl)
   have q106 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Ej 50) q7) (@Iff.refl _) q105
   have q107 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q22 16 (Ej 50) 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 17 _ 119 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 50)) (Tropic.Step.cmp_z _ _ _ _ q106) (Tropic.Mag.twoMark q5 q11)
   have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q23) _ (Tropic.Mag.plus _ _ _ _ q104 _ q107)
   have q109 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 16))))))) 119 rfl rfl
   have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 16 (Ej 50) 119 rfl rfl) q106 q9 _ q108 q109
   have q112 := fun (q89 : Tropic.Cmp q5 q36 q12 q21) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 4 q12 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 27 q21 119 rfl rfl) q89 (Tropic.Step.cmp_z _ _ _ _ q98)
     (Tropic.Mag.twoMark q5 q11) :); have q100 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 q11 q36 q10 _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 12 _ 119 rfl rfl) (@Tropic.Step.cost_lb q5 q10)
     (Tropic.Step.cmp_z _ _ _ _ q57) (@Tropic.Mag.twoMark q5 q11)) _ (Tropic.Mag.plus _ _ _ _ q96 _ q99) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) _ _
     (Tropic.spot_intro q5 q22 4 q12 119 rfl rfl) q98 q9 _ (Tropic.Mag.plus _ _ _ _ q92 _ q100) q101 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q110) :)
   have q113 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q22 27 q21 119 rfl rfl) q112
   have q114 := Tropic.Lin.plus _ _ _ _ _ q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 27))) q113
   have q116 := Tropic.Lin.ofGood _ _ false q12 true _ _ (@Tropic.spot_intro q5 q22 26 _ 119 rfl rfl) q48
   have q119 := fun (q87 : ¬Tropic.Cmp q5 q36 q12 q19) => have q115 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 14 q19 119 rfl rfl) q87 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 119 26))) q116 (Tropic.Pack.spot (Nat.pow 119 14)) q115 :); (Tropic.Lin.finish q5 q22 false q12 true (Tropic.Pack.spot (Nat.pow 119 4)) (Tropic.spot_intro q5 q22 4 q12 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 26)) (Tropic.Pack.spot (Nat.pow 119 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 119 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 14)) (Tropic.Pack.spot (Nat.pow 119 4))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 119 28)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 119 26))) (Tropic.Pack.spot (Nat.pow 119 14)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q117) 0 (@Tropic.checked q5 q22 _ 119 rfl rfl)
                                                                             (Tropic.Step.cmp_z _ _ _ _ q98) :)
   have q122 := fun (q86 : Tropic.Good q5 true false q19) => have q120 := (Tropic.Step.sign_zero _ _ q86 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q12) (@And.left _ _ (@Ej_trigger _))) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) (Tropic.Step.cmp_z _ _ _ _ q98) q120 :)
   have q124 := fun (q72 : ¬Tropic.Promo q5 true q19 (Playhouse.fader z)) => have q77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 9)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q76 q72) :); (Tropic.Lin.finish q5 q22 true q19 false (Tropic.Pack.spot (Nat.pow 119 14)) (Tropic.spot_intro q5 q22 14 q19 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 25)) (Tropic.Pack.spot (Nat.pow 119 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 9)))))
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 26)) (Tropic.Pack.spot (Nat.pow 119 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 119 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 14)) (Tropic.Pack.spot (Nat.pow 119 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 119 28)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 25)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 27))
                                                        (Tropic.Pack.spot (Nat.pow 119 26))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q85) 0 (@Tropic.checked q5 q22 _ 119 rfl rfl) q122 :)
   have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
   have q126 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) (Tropic.Step.cmp_z _ _ _ _ q98)
   have q127 := Tropic.Step.inv_good q5 (Playhouse.fader z) ((Playhouse.fader z)⁻¹) rfl false false
   have q129 := fun (q71 : Tropic.Good q5 true true q18) => have q128 := (Iff.mp q127 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q18 9 rfl) (@Tropic.Step.sign_zero q5 q18 (@Tropic.Step.pow_even q5 _ q18 5 rfl) q71)) :);
     (Tropic.Step.cmp_link _ q36 _ _ q125 q126 q128 :)
   have q131 := fun (q59 : ¬Tropic.Promo q5 true q18 q16) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) q59 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 119 7))) q65 _ q69 :); (Tropic.Lin.finish q5 q22 true q18 true (Tropic.Pack.spot (Nat.pow 119 11)) (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 119 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 23)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 119 24)) (Tropic.Pack.spot (Nat.pow 119 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 23))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 119 7))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 24)) 2))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q70) 1 (@Tropic.checked q5 q22 _ 119 rfl rfl) q129 :)
   have q132 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131)
   have q135 := fun (q133 : Tropic.Good q5 false false q18) => Tropic.Step.cmp_link _ q36 _ _ q125 q126 (@Iff.mp _ _ q127 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q18 9 rfl) q133))
   have q138 := fun (q136 : ¬Tropic.Good q5 true false q16) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q131) (Tropic.Step.sign_cover _ _ q136)
   have q139 := Tropic.Step.prod_sign q5 q14 q16 q17 rfl false false (trop_hnatCast (hcard (Playhouse.Pod z))) (Classical.byContradiction q138)
   have q141 := fun (q34 : Tropic.Good q5 true true q17) => Tropic.Step.prod_nz q5 q14 q16 q17 rfl q58 (Tropic.Step.cmp_link _ q36 _ _ q132 q135) (Tropic.Step.sign_zero _ _ q139 q34)
   have q143 := fun (q26 : ¬Tropic.Promo q5 false q17 q13) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 5 q13 119 rfl rfl) q26 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 119 5)) q29
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 22))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q30 q31) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q28) _ q32 :);
     (Tropic.Lin.finish q5 q22 true q17 true (Tropic.Pack.spot (Nat.pow 119 8)) (Tropic.spot_intro q5 q22 8 q17 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 119 5)) (Tropic.Pack.spot (Nat.pow 119 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 21))
        (Tropic.Pack.spot (Nat.pow 119 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 22)) (Tropic.Pack.spot (Nat.pow 119 21))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 119 20)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 22))))) q33 0 (@Tropic.checked q5 q22 _ 119 rfl rfl) q141 :)
   have q144 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q143)
   have q145 := Tropic.Step.prod_nz q5 q14 q16 q17 rfl q58 (Tropic.Step.cmp_link _ q36 _ _ q132 q135)
   have q150 := Tropic.Mag.ofUnit _ _ q2 _ q23
   have q151 := Tropic.Mag.strong _ _ q2 _ _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) q57 q9
   have q152 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 q2 _ (@Tropic.Mag.negUnit q5 q22 _ (@Tropic.Mag.ofMul q5 q22 q14 _ (Tropic.spot_intro q5 q22 6 q14 119 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) q17 _
     (Tropic.spot_intro q5 q22 8 q17 119 rfl rfl) rfl q145))) _ q151
   have q154 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q14 119 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q5 q2)
   have q156 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 34 _ 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 33 _ 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 32 _ 119 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzTimes q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 24 _ 119 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) _ _ q60 (@Tropic.Op.subRow q5 _ q18)) 2)
   have q157 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 33 _ 119 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 31 _ 119 rfl rfl)
     (@Tropic.Op.subRow q5 _ q16)) _ q156
   have q158 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.radd q5 q22 q20 _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 31 _ 119 rfl rfl) _ _
     (@Tropic.spot_intro q5 q22 32 _ 119 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q22 _ q62)) _ q157
   have q159 := Tropic.spot_intro q5 q22 34 (Tropic.Op.sub q5 (vo f / q3) (y f - q16)) 119 rfl rfl
   have q160 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) b)
   have q161 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q158) (Tropic.Pack.spot (Nat.pow 119 34)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q159 q160)
   have q164 := Tropic.spot_intro q5 q22 24 (Tropic.Op.sub q5 (Playhouse.fold z) q18) 119 rfl rfl
   have q165 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ q164 (Tropic.Step.of_zero _ _ true q67)
   have q166 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 24))) q165 2
   have q169 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q20 _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 31 _ 119 rfl rfl) _ _
     (@Tropic.spot_intro q5 q22 32 _ 119 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q62
   have q170 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 33 _ 119 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) _ _
     (@Tropic.spot_intro q5 q22 31 _ 119 rfl rfl) (@Tropic.Op.subRow q5 _ q16))) _ (@Tropic.Lin.rzPlus q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ q159 _ _ (@Tropic.spot_intro q5 q22 33 _ 119 rfl rfl) _ _
     (@Tropic.spot_intro q5 q22 32 _ 119 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ q63)
   have q171 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q169 _ q170)
   have q174 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) b)
   have q175 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 34))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q159 q174) _ q69
   have q177 := fun (q168 : ¬Tropic.Promo q5 false q18 q20) => have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) q168 :); have q173 := (Tropic.Lin.plus _ _ _ _ _ q171 (Tropic.Pack.spot
     (Nat.pow 119 15)) q172 :); (Tropic.Lin.finish q5 q22 true q18 true (Tropic.Pack.spot (Nat.pow 119 11)) (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 15)) (Tropic.Pack.spot (Nat.pow 119 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 32))))) (Tropic.Pack.plus
                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 23)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 33)) (Tropic.Pack.spot (Nat.pow 119 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 119 34)) (Tropic.Pack.spot (Nat.pow 119 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 32)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 119 24)) (Tropic.Pack.spot (Nat.pow 119 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 23))))) 2)))) (Tropic.Pack.spot (Nat.pow 119 15))) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 34))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 24)) 2))) (Tropic.Lin.plus _ _ _ _ _ q173 _ q175) 1 (@Tropic.checked q5 q22 _ 119 rfl rfl) q129 :)
   have q178 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q177)
   have q180 := fun (q155 : ¬Tropic.Cmp q5 q36 q20 q18) => have q162 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) q155 :); have q163 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 119 11))) q162 2 :); have q167 := (Tropic.Lin.plus _ _ _ _ _ q161 _ (Tropic.Lin.plus _ _ _ _ _ q163 _ q166) :);
     (Tropic.Lin.finish q5 q22 true q20 false (Tropic.Pack.spot (Nat.pow 119 15)) (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 119 15)) (Tropic.Pack.spot (Nat.pow 119 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 7)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 23)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 33)) (Tropic.Pack.spot (Nat.pow 119 7))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 119 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 34)) (Tropic.Pack.spot (Nat.pow 119 33))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 119 32))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 24)) (Tropic.Pack.spot (Nat.pow 119 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 23)))) 2)))) (Tropic.Pack.spot
        (Nat.pow 119 34))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 11))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 24))) 2))) q167 0
        (@Tropic.checked q5 q22 _ 119 rfl rfl) q178 :)
   have q181 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q177)
   have q182 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) (Classical.byContradiction q180) (Tropic.Step.cmp_link _ q36 _ _ q181 q135)
     (Tropic.Mag.twoMark q5 q2)
   have q183 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q182) _ (@Tropic.Mag.plus q5 q22 q2 _ (@Tropic.Mag.weak q5 q22 q2 q36 q18 _ (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) q16 _
     (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) q132 q135 (Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.weak q5 q22 q2 q36 q17 _ (Tropic.spot_intro q5 q22 8 q17 119 rfl rfl) q13 _ (Tropic.spot_intro q5 q22 5 q13 119 rfl rfl) q144 q145
     (Tropic.Mag.twoMark q5 q2)))
   have q186 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q23)
   have q188 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q23)
   have q189 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q2 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
   have q190 := Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q189)
   have q195 := Tropic.Mag.ofUnit _ _ q6 _ q23
   have q196 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 2))))))) 119 rfl rfl
   have q198 := fun (q187 : Tropic.Cmp q5 q36 (Tropic.Step.cost q5 q2) q7) => have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 q22 0 _ 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) q187 q190
     (Tropic.Mag.twoMark q5 q6) :); have q192 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q22 0 _ 119 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q188 _ q191) (@Tropic.checked q5 q22 _ 119 rfl rfl) :);
     have q193 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q22 0 _ 119 rfl rfl) q192 :); have q194 := (Tropic.Mag.plus _ _ _ _ q193 _ (@Tropic.Mag.weak q5 q22 q6 q36 q2 _ (Tropic.spot_intro q5 q22 2 q2 119 rfl rfl) _ _
     (@Tropic.spot_intro q5 q22 0 _ 119 rfl rfl) (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q189) (Tropic.Mag.twoMark q5 q6)) :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) _ _
     (Tropic.spot_intro q5 q22 2 q2 119 rfl rfl) q189 q9 _ (Tropic.Mag.plus _ _ _ _ q195 _ q194) q196 :); (Tropic.Mag.finish _ _ q197 :)
   have q199 := Tropic.Mag.weak _ _ _ q36 _ _ (@Tropic.spot_intro q5 q22 0 _ 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 2 q2 119 rfl rfl) (Tropic.Step.cost_ub _ _ q198) q190 (Tropic.Mag.twoMark q5 q11)
   have q200 := Tropic.spot_intro q5 q22 3 (Scale.v (EjS 50)) 119 rfl rfl
   have q203 := Tropic.Lin.ofGood _ _ false q2 true _ _ (@Tropic.spot_intro q5 q22 18 _ 119 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) rfl)
   have q207 := fun (q201 : ¬Tropic.Cmp q5 q36 q2 (Scale.v (EjS 50))) => have q202 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q200 q201 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 3))) q202
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 18))) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q2 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 18 _ 119 rfl rfl) _ _ q200 q2 _
     (Tropic.spot_intro q5 q22 2 q2 119 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q204 :); (Tropic.Lin.finish q5 q22 false q2 true (Tropic.Pack.spot (Nat.pow 119 2)) (Tropic.spot_intro q5 q22 2 q2 119 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 18)) (Tropic.Pack.spot (Nat.pow 119 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 119 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 119 18))))) q205 0 (@Tropic.checked q5 q22 _ 119 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q189) :)
   have q208 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q207) (Tropic.Step.cmp_z _ _ _ _ q189)
   have q209 := Tropic.Mag.weak _ _ _ _ _ _ q200 _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q208 q103
   have q210 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q2 119 rfl rfl) _ _ q200 (Classical.byContradiction q207) (Tropic.Step.cmp_z _ _ _ _ q189) (Tropic.Mag.twoMark q5 q11)
   have q211 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q186 _ q199) _ (Tropic.Mag.plus _ _ _ _ q209 _ q210)
   have q212 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q22 0 _ 119 rfl rfl) _ q211 (@Tropic.checked q5 q22 _ 119 rfl rfl)
   have q215 := Tropic.spot_intro q5 q22 10 ((Playhouse.fader z)⁻¹) 119 rfl rfl
   have q216 := Tropic.Mag.ofInv _ _ _ _ q76 _ _ q215 rfl (Tropic.Step.cmp_link _ q36 _ _ q125 q126)
   have q217 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q216)
   have q220 := fun (q218 : Tropic.Good q5 false false (Playhouse.fader z)⁻¹) => Tropic.Step.cmp_link _ q36 _ _ q125 q126 (@Iff.mp _ _ q127 q218)
   have q221 := Tropic.Mag.ofPow _ _ _ _ q215 _ _ (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) _ rfl q220
   have q222 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q217 10) _ (Tropic.Mag.ofUnit _ _ q11 _ q221)
   have q223 := Tropic.Mag.plus _ _ _ _ q222 _ (@Tropic.Mag.plus q5 q22 q11 _ q91 _ (@Tropic.Mag.weak q5 q22 q11 q36 q10 _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 12 _ 119 rfl rfl)
     (@Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q5 q11)))
   have q225 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q22 q11 _ (@Tropic.Mag.strong q5 q22 q11 _ q7 _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) q12 _ (Tropic.spot_intro q5 q22 4 q12 119 rfl rfl) q98 q9) 9) _
     (@Tropic.Mag.plus q5 q22 q11 _ (@Tropic.Mag.times q5 q22 q11 _ (@Tropic.Mag.weak q5 q22 q11 q36 q12 _ (Tropic.spot_intro q5 q22 4 q12 119 rfl rfl) q19 _ (Tropic.spot_intro q5 q22 14 q19 119 rfl rfl) (Classical.byContradiction q119)
     (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q5 q11)) 10) _ (@Tropic.Mag.times q5 q22 q11 _ (@Tropic.Mag.weak q5 q22 q11 q36 q19 _ (Tropic.spot_intro q5 q22 14 q19 119 rfl rfl) _ _ q76 q125 q126 (Tropic.Mag.twoMark q5 q11)) 10))
   have q226 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 11 q18 119 rfl rfl) (Classical.byContradiction q180) (Tropic.Step.cmp_link _ q36 _ _ q181 q135)
     (Tropic.Mag.twoMark q5 q11)
   have q228 := Tropic.spot_intro q5 q22 19 (total f) 119 rfl rfl
   have q229 := Tropic.spot_intro q5 q22 20 (vsum f / q3) 119 rfl rfl
   have q230 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q22 5 q13 119 rfl rfl) _ _ q228 _ _ q229 (Tropic.Op.subRow q5 (vsum f / q3) (total f))
   have q231 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 21 _ 119 rfl rfl) q17 _ (Tropic.spot_intro q5 q22 8 q17 119 rfl rfl) _ _ q228 (@Tropic.Op.subRow q5 _ q17)) _ (@Tropic.Lin.rzNeg q5 q22 _
     (@Tropic.Lin.radd q5 q22 _ _ q30 _ _ (@Tropic.spot_intro q5 q22 21 _ 119 rfl rfl) _ _ q229 (@Tropic.Op.subRow q5 _ _)))
   have q232 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q230 _ q231)
   have q234 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) a)
   have q236 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q143)
   have q238 := fun (q227 : ¬Tropic.Cmp q5 q36 q13 q17) => have q233 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 8 q17 119 rfl rfl) q227 :); have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 119 8))) q233 (Tropic.Pack.spot (Nat.pow 119 22)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q30 q234) :);
     (Tropic.Lin.finish q5 q22 true q13 false (Tropic.Pack.spot (Nat.pow 119 5)) (Tropic.spot_intro q5 q22 5 q13 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 5))
        (Tropic.Pack.spot (Nat.pow 119 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 21)) (Tropic.Pack.spot (Nat.pow 119 8)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 22)) (Tropic.Pack.spot (Nat.pow 119 21))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 119 20))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 8))) (Tropic.Pack.spot (Nat.pow 119 22)))) (Tropic.Lin.plus _ _ _ _ _ q232 _ q235) 0 (@Tropic.checked q5 q22 _ 119 rfl rfl) q236 :)
   have q239 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 5 q13 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q17 119 rfl rfl) (Classical.byContradiction q238) (Tropic.Step.cmp_link _ q36 _ _ q144 q145)
     (Tropic.Mag.twoMark q5 q11)
   have q241 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 33 _ 119 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) _ _
     (@Tropic.spot_intro q5 q22 31 _ 119 rfl rfl) (@Tropic.Op.subRow q5 _ q16))) _ (@Tropic.Lin.radd q5 q22 _ _ q159 _ _ (@Tropic.spot_intro q5 q22 33 _ 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 32 _ 119 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))
   have q242 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q20 _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 31 _ 119 rfl rfl) _ _
     (@Tropic.spot_intro q5 q22 32 _ 119 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q241
   have q246 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q131)
   have q248 := fun (q240 : ¬Tropic.Cmp q5 q36 q16 q20) => have q243 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) q240 :); have q244 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 119 15)) q243 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 34))) (@Tropic.Lin.ofGood q5 q22 _ q16 _ _ _ q159 q174) :); have q245 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q242) _ q244 :);
     (Tropic.Lin.finish q5 q22 true q16 true (Tropic.Pack.spot (Nat.pow 119 7)) (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 119 15)) (Tropic.Pack.spot (Nat.pow 119 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 33))
        (Tropic.Pack.spot (Nat.pow 119 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 34)) (Tropic.Pack.spot (Nat.pow 119 33))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 119 32)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 34))))) q245 0 (@Tropic.checked q5 q22 _ 119 rfl rfl) q246 :)
   have q249 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl) (Classical.byContradiction q248) (Tropic.Step.cmp_link _ q36 _ _ q132 q135)
     (Tropic.Mag.twoMark q5 q11)
   have q252 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 q10) (@Playhouse.pods z))
   have q258 := fun (q255 : Tropic.Good q5 true true q14) => have q256 := (Tropic.Step.sign_zero q5 q14 (trop_hnatCast (hcard (Playhouse.Pod z))) q255 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q57) q256 :)
   have q260 := fun (q250 : ¬Tropic.Cmp q5 q36 q14 q10) => have q251 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) q250 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 119 13))) q251 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 30))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q39 q252) :); have q254 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q14 _
     (@Tropic.Lin.radd q5 q22 _ _ q39 q10 _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) q14 _ (Tropic.spot_intro q5 q22 6 q14 119 rfl rfl) (@Tropic.Op.subRow q5 q14 q10))) _ q253 :);
     (Tropic.Lin.finish q5 q22 true q14 true (Tropic.Pack.spot (Nat.pow 119 6)) (Tropic.spot_intro q5 q22 6 q14 119 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 30)) (Tropic.Pack.spot
        (Nat.pow 119 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 30))))) q254 0
        (@Tropic.checked q5 q22 _ 119 rfl rfl) q258 :)
   have q261 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 6 q14 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 13 q10 119 rfl rfl) (Classical.byContradiction q260) q58 (Tropic.Mag.twoMark q5 q11)
   have q262 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q226 _ q239) _ (Tropic.Mag.plus _ _ _ _ q249 _ q261)
   have q264 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 119 1)) 11) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 6))
     (Tropic.Pack.spot (Nat.pow 119 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 9))
     (Tropic.Pack.spot (Nat.pow 119 10)))) 10) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 119 10)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 119 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 119 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 1)))) 9) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 4)))) 10)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 14)))) 10))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 119 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 119 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 119 6))))))))) 119 rfl rfl
   have q267 := fun (q1 : ¬(AlmostEq q2 (vsum f / q3) (total f) ∧ AlmostEq q2 (vo f / q3) (y f))) => have q185 := (fun (q25 : ¬Tropic.Cmp q5 q2 q7 q13) => have q148 := (fun (q146 : ¬Tropic.Cmp q5 q2 q7 q20) => q1 (@And.intro _ _
     (@Iff.mpr _ _ (@Iff.refl _) q25) (@Iff.mpr _ _ (@Iff.refl _) q146)) :); have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 15 q20 119 rfl rfl)
     (Classical.byContradiction q148) q9 (Tropic.Mag.rootMark q5 q2) :); have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q150 _ q149) _ q152 :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q22 5 q13 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) q25 (Tropic.Step.cmp_link _ q36 _ _ q144 q145) _ (Tropic.Mag.plus _ _ _ _ q153 _ q183) (@Tropic.checked q5 q22 _ 119 rfl rfl) :);
     (Tropic.Mag.finish _ _ q184 :) :); have q213 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 5 q13 119 rfl rfl) (Classical.byContradiction q185) q9 q212 :);
     have q214 := (Tropic.Mag.plus _ _ _ _ q213 _ (@Tropic.Mag.ofUnit q5 q22 q11 _ (@Tropic.Mag.ofMul q5 q22 q14 _ (Tropic.spot_intro q5 q22 6 q14 119 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 7 q16 119 rfl rfl) q17 _
     (Tropic.spot_intro q5 q22 8 q17 119 rfl rfl) rfl q145)) :); have q224 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q24 _ q214) _ q223 :); have q263 := (Tropic.Mag.plus _ _ _ _ q224 _ (Tropic.Mag.plus _ _ _ _ q225 _ q262) :);
     have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q7 119 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q12 119 rfl rfl) q98 q9 _ q263 q264 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q265 q110) :)
   exact Classical.byContradiction q267)

variable {f}

omit [z.OffBook] in
lemma Fit.regional (h : f.Fit) :
    f.s.Mod StageSize.R ∧ StageSize.R.Mod f.y := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.v StageSize.R
   let q6 := Tropic.Step.one q4
   let q8 := HB.a (Slot.I (s f))
   have q9 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q6) (@Iff.refl _) q9
   have q11 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   let q12 := Playhouse.bar z ^ 2
   let q13 := HB.b (Slot.I (s f))
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q15 := Tropic.Op.sub q4 q13 (2 * Slot.a (s f))
   let q16 := (Slot.a (s f))⁻¹
   let q17 := Slot.t (s f)
   let q18 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => y f) fun h => (Playhouse.high z).bar)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q12)
                                      fun h => q8) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q13 q12) fun h => q13))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => 2 * Slot.a (s f)) fun h => q15) (Tropic.fork q4 9
     (fun h => Tropic.Op.sub q4 q13 q8) fun h => Tropic.Op.sub q4 q16 q12)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => q16) fun h => q17) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 q17 q12) fun h => Tropic.Op.sub q4 (y f) q12))) }
   have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 0 q6 21 rfl rfl)
   have q20 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q19)
   have q21 := Tropic.spot_intro q4 q18 2 ((Playhouse.high z).bar) 21 rfl rfl
   have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z).u) (Playhouse.high z).bar q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   have q23 := Tropic.Mag.ofPow _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q22)
   have q24 := Tropic.Mag.ofUnit _ _ q5 _ q23
   have q25 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q18 0 q6 21 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.rootMark q4 q5)
   let q27 := Tropic.Step.two q4
   have q28 := Tropic.spot_intro q4 q18 7 (2 * Slot.a (s f)) 21 rfl rfl
   have q29 := Tropic.Op.scaleMul q4 2 q8 (2 * Slot.a (s f)) 1 2 rfl (Tropic.Op.castRow q4 2)
   have q30 := Tropic.Lin.rscale _ _ _ _ q28 _ _ (Tropic.spot_intro q4 q18 4 q8 21 rfl rfl) _ _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 q15 _ (Tropic.spot_intro q4 q18 8 q15 21 rfl rfl) _ _ q28 q13 _ (@Tropic.spot_intro q4 q18 6 q13 21 rfl rfl) (@Tropic.Op.subRow q4 q13 _)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 5 _ 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q13 _ (@Tropic.spot_intro q4 q18 6 q13 21 rfl rfl)
     (@Tropic.Op.subRow q4 q13 q12)) _ q31
   let q35 := Tropic.Step.zero q4
   have q39 := fun (q34 : Tropic.Good q4 false false q8) => have q36 := (Iff.mpr (Tropic.Step.inv_good q4 q8 q16 rfl false false) q34 :); have q37 := (Iff.mp (Tropic.Step.inv_good q4 q8 q16 rfl true true)
     (Tropic.Step.of_zero q4 q16 true q36) :); (@Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q35 q8) (HB.a_pos (Slot.I (s f))) q37 :)
   have q47 := And.right (@And.right _ _ (@And.right _ _ (@span z f h)))
   have q48 := @Iff.mp (Slot.b (s f) ≤ Playhouse.master z) (Tropic.Good q4 true true (Tropic.Op.sub q4 q13 q12)) (Tropic.Op.leSub q4 q13 q12) (And.left q47)
   have q49 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q4 q18 5 _ 21 rfl rfl) q48
   have q56 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 9 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q4 q18 4 q8 21 rfl rfl) q13 _ (@Tropic.spot_intro q4 q18 6 q13 21 rfl rfl)
     (@Tropic.Op.subRow q4 q13 q8))) 2
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 5 _ 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q13 _ (@Tropic.spot_intro q4 q18 6 q13 21 rfl rfl)
     (@Tropic.Op.subRow q4 q13 q12)) _ q56
   have q58 := Tropic.Lin.rzPlus _ _ _ q57 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rzNeg q4 q18 _ q30) _ (@Tropic.Lin.radd q4 q18 q15 _ (Tropic.spot_intro q4 q18 8 q15 21 rfl rfl) _ _ q28 q13 _
     (@Tropic.spot_intro q4 q18 6 q13 21 rfl rfl) (@Tropic.Op.subRow q4 q13 _)))
   have q63 := fun (q61 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q13 q8)) => Iff.mp (Tropic.Op.ltNot q4 q8 q13) (HB.lt (Slot.I (s f))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q13 q8) (@Tropic.Step.sign_cover q4 _ q61))
   have q64 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q4 q18 9 _ 21 rfl rfl) (Classical.byContradiction q63)
   have q65 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q64 2
   have q66 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (@Tropic.Lin.ofGood q4 q18 _ q15 _ _ _ (@Tropic.spot_intro q4 q18 5 _ 21 rfl rfl) q48) _ q65
   have q78 := fun (q7 : ¬Tropic.Cmp q4 q5 q8 q6) => have q44 := (fun (q33 : Tropic.Cmp q4 q27 q8 q12) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q8 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q33 q39 (Tropic.Mag.twoMark q4 q5) :); have q41 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ q40 :); have q42 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q20 _ q24) _ q41 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 q8 21 rfl rfl) q7 q11 _ q42 (@Tropic.checked q4 q18 _ 21 rfl rfl) :);
     (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q32) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3))) q45 :); have q53 := (fun (q26 : ¬Tropic.Cmp q4 q27 q8 q15) => have q50 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q18 8 q15 21 rfl rfl) q26 :);
     have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q49 (Tropic.Pack.spot (Nat.pow 21 8)) q50 :); (Tropic.Lin.finish q4 q18 true q8 true (Tropic.Pack.spot (Nat.pow 21 4))
     (Tropic.spot_intro q4 q18 4 q8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 2))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q51) 1 (@Tropic.checked q4 q18 _ 21 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q35 q8) (HB.a_pos (Slot.I
     (s f)))) :) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 8 q15 21 rfl rfl) (Classical.byContradiction q53) q39 (Tropic.Mag.twoMark q4 q5) :); have q70 := (fun
     (q67 : Tropic.Good q4 true false q15) => have q68 := (Tropic.Step.sign_zero _ _ q67 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q13 _) (@Params.b_le _)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q39 q68 :) :);
     have q72 := (fun (q55 : ¬Tropic.Cmp q4 q27 q15 q12) => have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q55 :); have q60 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q15 _ q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q59 :); (Tropic.Lin.finish q4 q18 true q15 false (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro q4 q18 8 q15 21 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 9)) 2))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q66) 0 (@Tropic.checked q4 q18 _ 21 rfl rfl) q70 :) :); have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q39 :);
     have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 8 q15 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) (Classical.byContradiction q72) q73 (Tropic.Mag.twoMark q4 q5) :);
     have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ (Tropic.Mag.plus _ _ _ _ q54 _ q74) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q20 _ q24) _ q75 :);
     have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q6 21 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 q8 21 rfl rfl) q7 q11 _ q76 (@Tropic.checked q4 q18 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :)
   have q82 := Tropic.spot_intro q4 q18 10 (Tropic.Op.sub q4 q16 q12) 21 rfl rfl
   have q83 := @Iff.mp (q16 ≤ Playhouse.master z) (Tropic.Good q4 true true (Tropic.Op.sub q4 q16 q12)) (Tropic.Op.leSub q4 q16 q12) (And.right q47)
   have q88 := fun (q86 : Tropic.Good q4 true true q16) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q35 q8) (HB.a_pos (Slot.I (s f))) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q8 q16 rfl true true) q86)
   have q90 := fun (q80 : ¬Tropic.Cmp q4 q27 q16 q12) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q80 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q82 q83) :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q16 _ (@Tropic.Lin.radd q4 q18 _ _
     (@Tropic.spot_intro q4 q18 10 _ 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q16 _ (Tropic.spot_intro q4 q18 11 q16 21 rfl rfl) (@Tropic.Op.subRow q4 q16 q12))) _ q84 :);
     (Tropic.Lin.finish q4 q18 true q16 true (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q4 q18 11 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot
        (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) q85 0
        (@Tropic.checked q4 q18 _ 21 rfl rfl) q88 :)
   have q93 := fun (q91 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q35 q8) (HB.a_pos (Slot.I (s f))) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q8 q16 rfl true true)
     (@Tropic.Step.of_zero q4 q16 _ q91))
   have q94 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 11 q16 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) (Classical.byContradiction q90) q93 (Tropic.Mag.twoMark q4 q5)
   have q95 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ q94
   have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q20 _ q24) _ q95
   have q98 := fun (q79 : ¬Tropic.Cmp q4 q5 q16 q6) => have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 11 q16 21 rfl rfl) q79 q11 _ q96
     (@Tropic.checked q4 q18 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :)
   have q102 := And.left (@And.right _ _ (@And.right _ _ (@span z f h)))
   have q103 := @Iff.mp (q17 ≤ Playhouse.master z) (Tropic.Good q4 true true (Tropic.Op.sub q4 q17 q12)) (Tropic.Op.leSub q4 q17 q12) q102
   have q104 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q4 q18 13 _ 21 rfl rfl) q103
   have q108 := fun (q100 : ¬Tropic.Cmp q4 q27 q17 q12) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q100 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ q17 _ (@Tropic.Lin.radd q4 q18 _ _
     (@Tropic.spot_intro q4 q18 13 _ 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q17 _ (Tropic.spot_intro q4 q18 12 q17 21 rfl rfl) (@Tropic.Op.subRow q4 q17 q12))) _ q105 :);
     (Tropic.Lin.finish q4 q18 true q17 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q4 q18 12 q17 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot
        (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) q106 0
        (@Tropic.checked q4 q18 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q35 q17) (@Slot.t_pos _)) :)
   have q111 := fun (q109 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q35 q17) (Slot.t_pos (s f)) (Tropic.Step.of_zero q4 q17 true q109)
   have q112 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 12 q17 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) (Classical.byContradiction q108) q111 (Tropic.Mag.twoMark q4 q5)
   have q113 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ q112
   have q114 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q20 _ q24) _ q113
   have q116 := fun (q99 : ¬Tropic.Cmp q4 q5 q17 q6) => have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 12 q17 21 rfl rfl) q99 q11 _ q114
     (@Tropic.checked q4 q18 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :)
   have q117 := @And.intro (Scale.Mod StageSize.R q16) (Scale.Mod StageSize.R q17) (Classical.byContradiction q98) (Classical.byContradiction q116)
   have q118 := @And.intro (Scale.Mod StageSize.R (Slot.a (s f))) _ (Classical.byContradiction q78) q117
   have q123 := @Iff.mp (y f ≤ Playhouse.master z) (Tropic.Good q4 true true (Tropic.Op.sub q4 (y f) q12)) (Tropic.Op.leSub q4 (y f) q12) (@And.left _ _ (@And.right _ _ (@span z f h)))
   have q124 := Tropic.Lin.ofGood _ _ _ (y f) _ _ _ (@Tropic.spot_intro q4 q18 14 _ 21 rfl rfl) q123
   have q136 := fun (q1 : ¬(Slot.Mod StageSize.R (s f) ∧ Scale.Mod StageSize.R (y f))) => have q120 := (fun (q2 : Tropic.Cmp q4 q5 (y f) q6) => have q119 := (@And.intro (Slot.Mod StageSize.R (s f)) (Scale.Mod StageSize.R (y f)) q118 q2 :);
     (q1 q119 :) :); have q129 := (fun (q127 : Tropic.Good q4 true true (y f)) => have q128 := (Tropic.Step.sign_zero q4 (y f) (@And.left _ _ (@span z f h)) q127 :); (Tropic.Step.cmp_z _ _ _ _ q120 q128 :) :); have q131 := (fun
     (q121 : ¬Tropic.Cmp q4 q27 (y f) q12) => have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) q121 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q18 _ _ _ (@Tropic.Lin.radd q4 q18 _ _
     (@Tropic.spot_intro q4 q18 14 _ 21 rfl rfl) q12 _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 (y f) 21 rfl rfl) (@Tropic.Op.subRow q4 _ q12))) _ q125 :); (Tropic.Lin.finish q4 q18 true (y f) true
     (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q4 q18 1 (y f) 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))) q126 0 (@Tropic.checked q4 q18 _ 21 rfl rfl) q129 :) :);
     have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 (y f) 21 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 q12 21 rfl rfl) (Classical.byContradiction q131) (Tropic.Step.cmp_z _ _ _ _ q120) (Tropic.Mag.twoMark q4 q5) :);
     have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ q132 :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q20 _ q24) _ q133 :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) q120 q11 _ q134 (@Tropic.checked q4 q18 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :)
   exact Classical.byContradiction q136)

omit [z.OffBook] in
lemma Fit.normal (h : f.Fit) :
    f.s.Mod Ceiling ∧ Ceiling.Mod f.y ∧ Ceiling.Mod f.total ∧ Ceiling.Mod f.earn := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Ej 0
   let q6 := Ej 17
   let q7 := Tropic.Step.one q4
   have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q6 q7) (@Iff.refl _) q2
   let q9 := Scale.v (EjS 17)
   have q10 := Tropic.Step.cmp_link q4 q9 q6 q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q11 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
   have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q6 (Ej 50) q7) (@Iff.refl _) q11
   let q13 := Tropic.Step.cost q4 (Scale.v StageSize.R)
   let q14 := Scale.v (EjS 50)
   let q15 := Tropic.Step.cost q4 q14
   let q16 := Scale.v Ceiling
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q18 := Tropic.Op.sub q4 2 q16
   let q19 := Q 510000000
   let q20 := Q 300000000
   let q21 := HB.ell (Slot.I (s f))
   let q22 := Tropic.Op.sub q4 q7 q21
   let q23 := Scale.v (View.level View.mid)
   let q24 := Tropic.Step.cost q4 q23
   let q25 := Tropic.Step.cost q4 q9
   let q26 := Tropic.Op.sub q4 2 q23
   let q27 := HB.a (Slot.I (s f))
   let q28 := (Slot.a (s f))⁻¹
   let q29 := Slot.t (s f)
   let q30 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 16 (Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q13) fun h => q7) (Tropic.fork q4 2 (fun h => Scale.v StageSize.R) fun h => q15))
                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q16) fun h => q16) (Tropic.fork q4 6 (fun h => q14) fun h => q18))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h =>
                                      Ej 50) fun h => y f) (Tropic.fork q4 10 (fun h => q19) fun h => Tropic.Step.cost q4 q6)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q6) fun h => q20) (Tropic.fork q4 14 (fun h => 2)
                                      (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 q16 q14) fun h => q22))))) (Tropic.fork q4 24 (Tropic.fork q4 20 (Tropic.fork q4 18 (Tropic.fork q4 17 (fun h => q21) fun h => Tropic.Op.sub q4 2 q14)
     (Tropic.fork q4 19 (fun h => q9) fun h => Tropic.Op.sub q4 2 q9)) (Tropic.fork q4 22 (Tropic.fork q4 21 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 23 (fun h => Tropic.Op.sub q4 q5 q19) fun h => q24)))
     (Tropic.fork q4 28 (Tropic.fork q4 26 (Tropic.fork q4 25 (fun h => q23) fun h => Advert.total f) (Tropic.fork q4 27 (fun h => q25) fun h => q26)) (Tropic.fork q4 30 (Tropic.fork q4 29 (fun h => Tropic.Op.sub q4 q23 q9) fun h =>
     Advert.total f + y f - Slot.mu (s f)) (Tropic.fork q4 31 (fun h => q27) (Tropic.fork q4 32 (fun h => q28) fun h => q29))))) }
   have q31 := Tropic.spot_intro q4 q30 4 (Tropic.Step.cost q4 q16) 23 rfl rfl
   let q32 := Tropic.Mag.join q4 q6 q16
   have q33 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q32 q20)
   have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
   have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q30 14 2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 15 _ 23 rfl rfl) q14 _ (@Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) q16 _
     (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) (@Tropic.Op.subRow q4 q16 q14)))
   have q38 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 q22 _ (@Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q21 _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q7 _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 q21))) 2
   have q39 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 18 _ 23 rfl rfl) q14 _ (@Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 14 2 23 rfl rfl)
     (@Tropic.Op.subRow q4 _ q14))
   have q40 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
   have q43 := Tropic.spot_intro q4 q30 15 (Tropic.Op.sub q4 q16 q14) 23 rfl rfl
   have q44 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q16 q14) rfl)
   have q47 := fun (q45 : ¬Tropic.Good q4 true false q22) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q4 q21 q7) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q7 q21) (@Tropic.Step.sign_cover q4 q22 q45))
   have q48 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) (Classical.byContradiction q47)
   have q49 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q48 2
   have q50 := Tropic.spot_intro q4 q30 18 (Tropic.Op.sub q4 2 q14) 23 rfl rfl
   have q51 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q14)) (Tropic.Op.leSub q4 2 q14) (Scale.two_le (EjS 50))
   have q52 := Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q50 q51)
   have q53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q43 q44) _ q52
   have q55 := fun (q35 : ¬Tropic.Promo q4 true q21 q16) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) q35 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 5))) q41 :); (Tropic.Lin.finish q4 q30 true q21 true (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18))
                                 (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15))
                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q53) 1
                                 (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q21) (@HB.ell_pos _)) :)
   have q56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55)
   let q58 := Tropic.Step.zero q4
   have q60 := fun (q57 : Tropic.Good q4 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q4 true true q21) (Tropic.Op.ltNot q4 q58 q21) (HB.ell_pos (Slot.I (s f))) (Tropic.Step.of_zero q4 q21 true q57)
   let q61 := Tropic.Step.two q4
   have q62 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q32 q20)
   have q63 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q4 q16) (Tropic.Step.cmp_link _ q61 _ _ q56 q60) q62
   have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q31 q34) _ q63
   have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl)
   have q67 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q66)
   have q70 := fun (q68 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q68)
   have q75 := fun (q65 : Tropic.Cmp q4 q61 q15 q7) => have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) q65 q70 (Tropic.Mag.twoMark q4 q6) :);
     have q72 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q67 _ q71) (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q72 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) q12 q10 _ q73 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :)
   have q76 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q75) q70 q62
   have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ q36) _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 q18 _ (Tropic.spot_intro q4 q30 7 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q30 14 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ q16)))
   have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ q43 q14 _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) (@Tropic.Op.subRow q4 q16 q14))) _
     (@Tropic.Lin.rzTimes q4 q30 _ (@Tropic.Lin.radd q4 q30 q22 _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q21 _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl)
     (@Tropic.Op.subRow q4 q7 q21)) 2)
   have q80 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q78 _ q79)
   have q83 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q4 q30 _ q38 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 20 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q30 14 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
   have q84 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q83) _ q49
   have q86 := Tropic.spot_intro q4 q30 20 (Tropic.Op.sub q4 2 q9) 23 rfl rfl
   have q87 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q9)) (Tropic.Op.leSub q4 2 q9) (Scale.two_le (EjS 17))
   have q90 := fun (q82 : ¬Tropic.Promo q4 true q21 q9) => have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) q82 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 19))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q86 q87) :);
     (Tropic.Lin.finish q4 q30 true q21 true (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16))
        (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 14)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))))
        (Tropic.Lin.plus _ _ _ _ _ q84 _ q88) 1 (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q58 q21) (HB.ell_pos (Slot.I (s f)))) :)
   have q91 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90)
   have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q61 _ _ q91 q60) (Tropic.Mag.rootMark q4 q6)
   have q93 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) q91 q60 (Tropic.Mag.twoMark q4 q6)
   have q98 := fun (q94 : ¬Tropic.Promo q4 true q21 q14) => have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q30 _ q21 _
     (@Tropic.Lin.rzPlus q4 q30 _ q36 _ q39)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q95 :);
     (Tropic.Lin.finish q4 q30 true q21 true (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16))
        (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18)))))
        (Tropic.Lin.plus _ _ _ _ _ q96 _ q52) 1 (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q58 q21) (HB.ell_pos (Slot.I (s f)))) :)
   have q99 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98)
   have q106 := fun (q81 : Tropic.Cmp q4 q61 q14 q21) => have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q81 (Tropic.Step.cmp_link _ q61 _ _ q99 q60)
     (Tropic.Mag.twoMark q4 q6) :); have q101 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q93 _ q100) :); have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q30 q6 _ q67 _ (@Tropic.Mag.weak q4 q30 q6 q61 q15 _
     (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q75) q70 (Tropic.Mag.twoMark q4 q6))) _ q101 :); have q103 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) _ q102 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl)
     (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q103 :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) q12 q10 _ q104
     (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :)
   have q107 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q106
   have q108 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q107 2
   have q111 := Tropic.spot_intro q4 q30 2 (Scale.v StageSize.R) 23 rfl rfl
   have q115 := fun (q113 : Tropic.Good q4 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q58 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q20 true q113)
   have q116 := Tropic.Mag.ofUnit _ _ q61 _ (Tropic.Mag.negUnit _ _ _ q66)
   have q119 := fun (q117 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q117)
   have q123 := @Iff.mp _ (¬Tropic.Cmp q4 q61 q20 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q124 := Tropic.checked q4 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 13))))) 23 rfl rfl
   have q126 := fun (q112 : Tropic.Cmp q4 q61 q13 q7) => have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) q112 q119 (Tropic.Mag.rootMark q4 q61) :);
     have q121 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q116 _ q120) (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 13 q20 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) q115 q121 :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q30 13 q20 23 rfl rfl) q123 q10 _ q122 q124 :); (Tropic.Mag.finish _ _ q125 :)
   have q127 := Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.cost_ub _ _ q126) q119
   have q128 := Tropic.Mag.weak _ _ _ _ _ _ q111 _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) q127 (@Tropic.Mag.rightMark q4 _ q6 q20 (@Tropic.Mag.rootMark q4 _))
   have q132 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 q22 _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q21 _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q7 _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 q21)))
   have q136 := fun (q134 : ¬Tropic.Good q4 true false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q4 true true q21) (Tropic.Op.ltNot q4 q58 q21) (HB.ell_pos (Slot.I (s f))) (Tropic.Step.sign_cover _ _ q134)
   have q137 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) (Classical.byContradiction q136)
   have q141 := fun (q139 : Tropic.Good q4 true true q22) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q4 q21 q7) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q7 q21) q139)
   have q143 := fun (q131 : ¬Tropic.Cmp q4 q61 q22 q7) => have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) q131 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1))) q133 (Tropic.Pack.spot (Nat.pow 23 17)) q137 :); (Tropic.Lin.finish q4 q30 true q22 true (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q138) 0
                                                                          (@Tropic.checked q4 q30 _ 23 rfl rfl) q141 :)
   have q147 := fun (q144 : Tropic.Good q4 false false q22) => have q145 := (@Iff.mpr _ (Tropic.Good q4 true true q22) (Tropic.Op.leSub q4 q7 q21) (Tropic.Step.of_zero _ _ true q144) :);
     (@Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q4 q21 q7) (Slot.ell_lt (s f)) q145 :)
   have q148 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (Classical.byContradiction q143) q147 (Tropic.Mag.rootMark q4 q61)
   have q154 := fun (q129 : Tropic.Cmp q4 q61 (Scale.v StageSize.R) q22) => have q130 := (Tropic.Mag.weak _ _ _ _ _ _ q111 _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q129 q127 (Tropic.Mag.rootMark q4 q61) :);
     have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q30 q61 _ q116 _ (@Tropic.Mag.weak q4 q30 q61 q61 q13 _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ _ q111 (Tropic.Step.cost_ub _ _ q126) q119
     (Tropic.Mag.rootMark q4 q61))) _ (Tropic.Mag.plus _ _ _ _ q130 _ q148) :); have q150 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ q149 (@Tropic.checked q4 q30 _ 23 rfl rfl) :);
     have q151 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) q150 :); have q152 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q66) _ q151 :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) q126 q10 _ q152 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q153 :)
   let q155 := Tropic.Mag.join q4 q6 q20
   have q156 := Tropic.Mag.strong _ _ q155 _ _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) _ _ q111 q154 q147
   have q163 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q155)
   have q164 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q30 11 _ 23 rfl rfl) q163
   have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q155 _ q66) _ q164
   have q167 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q30 21 _ 23 rfl rfl) (Tropic.Mag.rootMark q4 q5)
   have q168 := Tropic.Mag.ofUnit _ _ q5 _ q66
   have q170 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 23 _ 23 rfl rfl) q19 _ (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) q5 _
     (Tropic.spot_intro q4 q30 22 q5 23 rfl rfl) (@Tropic.Op.subRow q4 q5 q19)))
   have q172 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q5 q19)) (Tropic.Op.eqSub q4 q5 q19) (And.left (And.right (Ej_trigger 0)))
   have q173 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q4 q30 23 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q172)
   have q176 := fun (q169 : ¬Tropic.Promo q4 true q19 q5) => have q171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q30 22 q5 23 rfl rfl) q169 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 22))) q171 (Tropic.Pack.spot (Nat.pow 23 23)) q173 :); (Tropic.Lin.finish q4 q30 true q19 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.spot (Nat.pow 23 23)))) (Tropic.Lin.plus _ _ _ _ _ q170 _ q174) 0
                                                                           (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q58 q19) (@And.left _ _ (@Q_large _))) :)
   have q177 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q176)
   have q178 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 510000000 rfl
   have q179 := @Iff.mp _ (¬Tropic.Cmp q4 q20 q19 q7) (@Iff.refl _) (Q_gap q178)
   have q180 := Tropic.Step.cmp_link _ q61 _ _ q177 (Tropic.Step.cmp_z _ _ _ _ q179)
   have q181 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q4 q30 22 q5 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 21 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q5) q180 (Tropic.Mag.twoMark q4 q5)
   have q185 := fun (q166 : Tropic.Cmp q4 q61 q6 q19) => have q182 := (Tropic.Mag.plus _ _ _ _ q181 _ (@Tropic.Mag.plus q4 q30 q5 _ (@Tropic.Mag.weak q4 q30 q5 q61 q19 _ (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) q5 _
     (Tropic.spot_intro q4 q30 22 q5 23 rfl rfl) q177 (Tropic.Step.cmp_z _ _ _ _ q179) (Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q30 q5 q61 q6 _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) q19 _
     (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) q166 (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 q5))) :); have q183 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q168 _ q167) _ q182 :);
     have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) q8 q10 _ q183 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q184 :)
   have q186 := Tropic.Mag.strong _ _ q155 _ _ _ (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) q185 (Tropic.Step.cmp_z _ _ _ _ q179)
   have q187 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q30 q155 q61 q6 _ (@Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 11 _ 23 rfl rfl) (@Tropic.Step.cost_lb q4 q6) (Tropic.Step.cmp_z _ _ _ _ q8)
     (Tropic.Mag.twoMark q4 q155)) _ q186
   have q188 := Tropic.checked q4 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) 23 rfl rfl
   have q189 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) q179 q10 _ (Tropic.Mag.plus _ _ _ _ q165 _ q187) q188
   have q191 := fun (q110 : Tropic.Cmp q4 q61 q14 q22) => have q157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q110 (Tropic.Step.cmp_link _ q61 _ _ q99 q60)
     (Tropic.Mag.twoMark q4 q155) :); have q158 := (Tropic.Mag.plus _ _ _ _ q128 _ (Tropic.Mag.plus _ _ _ _ q156 _ q157) :); have q159 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.ofUnit q4 q30 _ _
     (Tropic.Mag.negUnit _ _ _ q66)) _ (@Tropic.Mag.weak q4 q30 _ q61 q15 _ (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q75) q70
     (@Tropic.Mag.twoMark q4 _))) _ q158 :); have q160 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) _ q159 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q160 :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) q12 q10 _ q161 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q162 q189) :)
   have q192 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q191
   have q193 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q192 2
   have q194 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15)) (@Tropic.Lin.ofGood q4 q30 _ q14 _ _ _ q43 q44) _ q193
   have q197 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q98)
   have q199 := fun (q77 : ¬Tropic.Cmp q4 q61 q14 q18) => have q109 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q30 7 q18 23 rfl rfl) q77 :); have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 23 7)) q109 _ q194 :); have q196 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q80 _ q108) _ q195 :);
     (Tropic.Lin.finish q4 q30 true q14 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
        (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot
        (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 1)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15))
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) 2)))) q196 0 (@Tropic.checked q4 q30 _ 23 rfl rfl) q197 :)
   have q200 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 7 q18 23 rfl rfl) (Classical.byContradiction q199) (Tropic.Step.cmp_link _ q61 _ _ q99 q60) q62
   have q202 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q4 q30 _ (@Tropic.Lin.radd q4 q30 q18 _ (Tropic.spot_intro q4 q30 7 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q30 14 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ q16)) _ q38)
   have q205 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) (Classical.byContradiction q136)
   have q206 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 17)) q205 2
   have q207 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) (Classical.byContradiction q47)
   have q208 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q207 2
   have q213 := fun (q210 : Tropic.Good q4 true false q18) => have q211 := (Tropic.Step.sign_zero _ _ q210 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q16) (@Scale.two_le _)) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q199) (Tropic.Step.cmp_link _ q61 _ _ q99 q60) q211 :)
   have q215 := fun (q201 : ¬Tropic.Cmp q4 q61 q18 q16) => have q203 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) q201 :); have q204 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q18 _ q202) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q203 :); have q209 := (Tropic.Lin.plus _ _ _ _ _ q204 _ (Tropic.Lin.plus _ _ _ _ _ q206 _ q208) :);
     (Tropic.Lin.finish q4 q30 true q18 false (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q4 q30 7 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 1))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 2) (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 23 16)) 2))) q209 0 (@Tropic.checked q4 q30 _ 23 rfl rfl) q213 :)
   have q216 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q199) (Tropic.Step.cmp_link _ q61 _ _ q99 q60)
   have q217 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 7 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) (Classical.byContradiction q215) q216 q62
   have q218 := Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q200 _ q217)
   have q219 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q64 _ q218) (@Tropic.checked q4 q30 _ 23 rfl rfl)
   have q220 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q12) q219
   have q221 := Tropic.checked q4 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 8))))) 23 rfl rfl
   have q222 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) q12 q10 _ q220 q221
   have q229 := fun (q225 : Tropic.Good q4 false false q27) => have q226 := (Iff.mpr (Tropic.Step.inv_good q4 q27 q28 rfl false false) q225 :); have q227 := (Iff.mp (Tropic.Step.inv_good q4 q27 q28 rfl true true)
     (Tropic.Step.of_zero q4 q28 true q226) :); (@Iff.mp (0 < q27) (¬Tropic.Good q4 true true q27) (Tropic.Op.ltNot q4 q58 q27) (HB.a_pos (Slot.I (s f))) q227 :)
   have q230 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q30 _ q61 q13 _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ _ q111 (Tropic.Step.cost_ub _ _ q126) q119 q62) _ (@Tropic.Mag.weak q4 q30 _ q20 _ _ q111 q7 _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) q127 (@Tropic.Mag.rightMark q4 _ q32 q20 q33))
   have q231 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (Tropic.Mag.negUnit _ _ _ q66)) _ q230
   have q232 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ q231 (@Tropic.checked q4 q30 _ 23 rfl rfl)
   have q233 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 31 q27 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.left _ _ (@And.left _ _ (@regional z f h))) q229 q232
   have q235 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ q66) _ (@Tropic.Mag.marked q4 q30 _ q6 _ (@Tropic.spot_intro q4 q30 11 _ 23 rfl rfl) (@Tropic.Mag.leftMark q4 _ q6 q16
     (Tropic.Mag.leftMark _ _ _ _ q33)))) _ (@Tropic.Mag.plus q4 q30 _ _ (@Tropic.Mag.weak q4 q30 _ q61 q6 _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 11 _ 23 rfl rfl) (@Tropic.Step.cost_lb q4 q6)
     (Tropic.Step.cmp_z _ _ _ _ q8) q62) _ (@Tropic.Mag.strong q4 q30 _ q61 q19 _ (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) q185 (Tropic.Step.cmp_z _ _ _ _ q179)))
   have q236 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) q179 q10 _ q235 q188
   have q238 := fun (q224 : ¬Tropic.Cmp q4 q16 q27 q7) => have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 31 q27 23 rfl rfl) q224 q10 _ q233
     (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q237 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q234) q236 :); (Tropic.Mag.finish _ _ q237 :)
   have q240 := And.left (@And.right _ _ (@And.left _ _ (@regional z f h)))
   have q243 := fun (q241 : Tropic.Good q4 false false q28) => @Iff.mp (0 < q27) (¬Tropic.Good q4 true true q27) (Tropic.Op.ltNot q4 q58 q27) (HB.a_pos (Slot.I (s f))) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q27 q28 rfl true true)
     (@Tropic.Step.of_zero q4 q28 _ q241))
   have q244 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 32 q28 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) q240 q243 q232
   have q247 := fun (q239 : ¬Tropic.Cmp q4 q16 q28 q7) => have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 32 q28 23 rfl rfl) q239 q10 _ q244
     (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q246 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q245) q236 :); (Tropic.Mag.finish _ _ q246 :)
   have q249 := And.right (@And.right _ _ (@And.left _ _ (@regional z f h)))
   have q252 := fun (q250 : Tropic.Good q4 false false q29) => @Iff.mp (0 < q29) (¬Tropic.Good q4 true true q29) (Tropic.Op.ltNot q4 q58 q29) (Slot.t_pos (s f)) (Tropic.Step.of_zero q4 q29 true q250)
   have q253 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 33 q29 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) q249 q252 q232
   have q256 := fun (q248 : ¬Tropic.Cmp q4 q16 q29 q7) => have q254 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 33 q29 23 rfl rfl) q248 q10 _ q253
     (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q255 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q254) q236 :); (Tropic.Mag.finish _ _ q255 :)
   have q257 := @And.intro (Scale.Mod Ceiling q28) (Scale.Mod Ceiling q29) (Classical.byContradiction q247) (Classical.byContradiction q256)
   have q258 := @And.intro (Scale.Mod Ceiling (Slot.a (s f))) _ (Classical.byContradiction q238) q257
   have q260 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q32)
   have q261 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q31 q260) _ (@Tropic.Mag.weak q4 q30 q32 q61 q16 _ (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q4 q16)
     (Tropic.Step.cmp_link _ q61 _ _ q56 q60) (@Tropic.Mag.twoMark q4 q32))
   have q262 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q75) q70 (Tropic.Mag.twoMark q4 q32)
   have q263 := Tropic.Mag.plus _ _ _ _ q262 _ (@Tropic.Mag.plus q4 q30 q32 _ (@Tropic.Mag.weak q4 q30 q32 q61 q14 _ (Tropic.spot_intro q4 q30 6 q14 23 rfl rfl) q18 _ (Tropic.spot_intro q4 q30 7 q18 23 rfl rfl)
     (Classical.byContradiction q199) (Tropic.Step.cmp_link _ q61 _ _ q99 q60) (Tropic.Mag.twoMark q4 q32)) _ (@Tropic.Mag.weak q4 q30 q32 q61 q18 _ (Tropic.spot_intro q4 q30 7 q18 23 rfl rfl) q16 _
     (Tropic.spot_intro q4 q30 5 q16 23 rfl rfl) (Classical.byContradiction q215) q216 (Tropic.Mag.twoMark q4 q32)))
   have q264 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 3 q15 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q261 _ q263) (@Tropic.checked q4 q30 _ 23 rfl rfl)
   have q265 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q12) q264
   have q266 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 8 (Ej 50) 23 rfl rfl) q12 q10 _ q265 q221
   have q267 := Tropic.spot_intro q4 q30 26 (Advert.total f) 23 rfl rfl
   have q268 := Tropic.Mag.ofUnit _ _ q32 _ (Tropic.Mag.negUnit _ _ _ q66)
   have q270 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q66)
   have q273 := fun (q271 : Tropic.Good q4 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q271)
   have q278 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ (@Tropic.spot_intro q4 q30 29 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) q23 _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl)
     (@Tropic.Op.subRow q4 q23 q9))) _ (@Tropic.Lin.radd q4 q30 _ _ q86 q9 _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 14 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ q9))
   have q279 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q30 _ q36 _ q38) _ q278
   have q282 := Tropic.spot_intro q4 q30 29 (Tropic.Op.sub q4 q23 q9) 23 rfl rfl
   have q283 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q23 q9) rfl)
   have q284 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 29)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q282 q283) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q86 q87)
   have q287 := fun (q277 : ¬Tropic.Promo q4 true q21 q23) => have q280 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) q277 :); have q281 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q21 _ q279) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q280 :); have q285 := (Tropic.Lin.plus _ _ _ _ _ q281 _ (Tropic.Lin.plus _ _ _ _ _ q49 _ q284) :);
     (Tropic.Lin.finish q4 q30 true q21 true (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16))
        (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 29)) (Tropic.Pack.spot
        (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 29)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 20)))))) q285 1 (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q58 q21) (HB.ell_pos (Slot.I (s f)))) :)
   have q288 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q287)
   have q289 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 24 q24 23 rfl rfl) (Tropic.Step.cost_lb q4 q23) (Tropic.Step.cmp_link _ q61 _ _ q288 q60) (Tropic.Mag.twoMark q4 q5)
   have q293 := fun (q291 : Tropic.Good q4 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q291)
   have q298 := fun (q290 : Tropic.Cmp q4 q61 q25 q7) => have q294 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 27 q25 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) q290 q293 (Tropic.Mag.twoMark q4 q5) :);
     have q295 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 27 q25 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q270 _ q294) (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q296 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q295 :); have q297 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) q8 q10 _ q296 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q297 :)
   have q299 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q4 q30 27 q25 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) (Tropic.Step.cost_ub _ _ q298) q293 (Tropic.Mag.twoMark q4 q5)
   have q301 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ q36) _ (@Tropic.Lin.rzTimes q4 q30 _ (@Tropic.Lin.radd q4 q30 q22 _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q21 _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q7 _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 q21)) 2)
   have q302 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 q26 _ (Tropic.spot_intro q4 q30 28 q26 23 rfl rfl) q23 _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q30 14 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ q23))) _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 _ _ q282 q9 _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) q23 _
     (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) (@Tropic.Op.subRow q4 q23 q9)))
   have q303 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q301 _ q302)
   have q305 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q30 _ q61 q13 _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ _ q111 (Tropic.Step.cost_ub _ _ q126) q119 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q30 _ q20 _ _ q111 q7 _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) q127 (@Tropic.Mag.rightMark q4 _ q5 q20 (@Tropic.Mag.rootMark q4 _)))
   have q306 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q30 _ _ (Tropic.Mag.negUnit _ _ _ q66)) _ q305
   have q307 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ q306 (@Tropic.checked q4 q30 _ 23 rfl rfl)
   have q308 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) q307
   have q309 := Tropic.Mag.plus _ _ _ _ q308 _ (@Tropic.Mag.weak q4 q30 _ q61 _ _ q111 q13 _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) (@Tropic.Step.cost_lb q4 _) q127 (@Tropic.Mag.twoMark q4 _))
   have q313 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q4 q30 _ (@Tropic.Lin.radd q4 q30 q22 _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q21 _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q7 _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 q21)))
   have q317 := fun (q312 : ¬Tropic.Cmp q4 q61 q21 q7) => have q314 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) q312 :); have q315 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1))) q314 (Tropic.Pack.spot (Nat.pow 23 16)) q48 :); (Tropic.Lin.finish q4 q30 true q21 true (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.spot (Nat.pow 23 16)))) (Tropic.Lin.plus _ _ _ _ _ q313 _ q315) 0
                                                                         (@Tropic.checked q4 q30 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q58 q21) (HB.ell_pos (Slot.I (s f)))) :)
   have q318 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (Classical.byContradiction q317) q60 (Tropic.Mag.rootMark q4 q61)
   have q324 := fun (q310 : Tropic.Cmp q4 q61 (Scale.v StageSize.R) q21) => have q311 := (Tropic.Mag.weak _ _ _ _ _ _ q111 _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q310 q127 (Tropic.Mag.rootMark q4 q61) :);
     have q319 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q30 q61 _ q116 _ (@Tropic.Mag.weak q4 q30 q61 q61 q13 _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ _ q111 (Tropic.Step.cost_ub _ _ q126) q119
     (Tropic.Mag.rootMark q4 q61))) _ (Tropic.Mag.plus _ _ _ _ q311 _ q318) :); have q320 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) _ q319 (@Tropic.checked q4 q30 _ 23 rfl rfl) :);
     have q321 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) q320 :); have q322 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q66) _ q321 :); have q323 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 0 q13 23 rfl rfl) q126 q10 _ q322 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q323 :)
   let q325 := Tropic.Mag.join q4 q5 q20
   have q326 := Tropic.Mag.strong _ _ q325 _ _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) _ _ q111 q324 q60
   have q332 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q325)
   have q333 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q30 21 _ 23 rfl rfl) q332
   have q334 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q325 _ q66) _ q333
   have q335 := Tropic.Mag.plus _ _ _ _ q334 _ (@Tropic.Mag.plus q4 q30 q325 _ (@Tropic.Mag.weak q4 q30 q325 q61 q5 _ (Tropic.spot_intro q4 q30 22 q5 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q30 21 _ 23 rfl rfl)
     (Tropic.Step.cost_lb q4 q5) q180 (Tropic.Mag.twoMark q4 q325)) _ (@Tropic.Mag.weak q4 q30 q325 q61 q19 _ (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) q5 _ (Tropic.spot_intro q4 q30 22 q5 23 rfl rfl) q177
     (Tropic.Step.cmp_z _ _ _ _ q179) (Tropic.Mag.twoMark q4 q325)))
   have q336 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 10 q19 23 rfl rfl) q179 q10 _ q335 (@Tropic.checked q4 q30 _ 23 rfl rfl)
   have q338 := fun (q304 : Tropic.Cmp q4 q61 q9 q21) => have q327 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q304 (Tropic.Step.cmp_link _ q61 _ _ q91 q60)
     (Tropic.Mag.twoMark q4 q325) :); have q328 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q30 _ q61 q25 _ (Tropic.spot_intro q4 q30 27 q25 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl)
     (Tropic.Step.cost_ub _ _ q298) q293 (@Tropic.Mag.twoMark q4 _)) _ (Tropic.Mag.plus _ _ _ _ q326 _ q327) :); have q329 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 27 q25 23 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q309 _ q328) (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q330 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.right _ _
     (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q329 :); have q331 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) q8 q10 _ q330
     (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q331 q336) :)
   have q339 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) q338
   have q340 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q339 2
   have q347 := fun (q341 : Tropic.Cmp q4 q61 q9 q22) => have q342 := (Tropic.Mag.plus _ _ _ _ q309 _ (@Tropic.Mag.plus q4 q30 q325 _ (@Tropic.Mag.weak q4 q30 q325 q61 q25 _ (Tropic.spot_intro q4 q30 27 q25 23 rfl rfl) q9 _
     (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) (Tropic.Step.cost_ub _ _ q298) q293 (Tropic.Mag.twoMark q4 q325)) _ (@Tropic.Mag.plus q4 q30 q325 _ (@Tropic.Mag.strong q4 q30 q325 q61 q22 _
     (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) _ _ q111 q154 q147) _ (@Tropic.Mag.weak q4 q30 q325 q61 q9 _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) q22 _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q341
     (Tropic.Step.cmp_link _ q61 _ _ q91 q60) (Tropic.Mag.twoMark q4 q325)))) :); have q343 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 27 q25 23 rfl rfl) _ q342 (@Tropic.checked q4 q30 _ 23 rfl rfl) :);
     have q344 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q343 :);
     have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) q8 q10 _ q344 (@Tropic.checked q4 q30 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q345 q336) :)
   have q348 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) q347
   have q349 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q348 2
   have q353 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q90)
   have q355 := fun (q300 : ¬Tropic.Cmp q4 q61 q9 q26) => have q350 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q30 28 q26 23 rfl rfl) q300 :); have q351 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 23 28)) q350 (Tropic.Pack.spot (Nat.pow 23 29)) (@Tropic.Lin.ofGood q4 q30 _ q9 _ _ _ q282 q283) :); have q352 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q303 _ q340) _ (Tropic.Lin.plus _ _ _ _ _ q349 _ q351) :);
     (Tropic.Lin.finish q4 q30 true q9 true (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16))
        (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 28)) (Tropic.Pack.spot
        (Nat.pow 23 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 29)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 25))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) 2) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 23 28)) (Tropic.Pack.spot (Nat.pow 23 29))))) q352 0 (@Tropic.checked q4 q30 _ 23 rfl rfl) q353 :)
   have q356 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 28 q26 23 rfl rfl) (Classical.byContradiction q355) (Tropic.Step.cmp_link _ q61 _ _ q91 q60) (Tropic.Mag.twoMark q4 q5)
   have q358 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q4 q30 _ q38 _ (@Tropic.Lin.radd q4 q30 q26 _ (Tropic.spot_intro q4 q30 28 q26 23 rfl rfl) q23 _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q30 14 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ q23)))
   have q359 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q4 q30 17 q21 23 rfl rfl) (Classical.byContradiction q136)
   have q360 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 17)) q359 2
   have q361 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q358) _ q360
   have q363 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q4 q30 16 q22 23 rfl rfl) (Classical.byContradiction q47)
   have q364 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q363 2
   have q369 := fun (q366 : Tropic.Good q4 true false q26) => have q367 := (Tropic.Step.sign_zero _ _ q366 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q23) (@Scale.two_le _)) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q355) (Tropic.Step.cmp_link _ q61 _ _ q91 q60) q367 :)
   have q371 := fun (q357 : ¬Tropic.Cmp q4 q61 q26 q23) => have q362 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) q357 :); have q365 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 25))) q362 _ q364 :); (Tropic.Lin.finish q4 q30 true q26 false (Tropic.Pack.spot (Nat.pow 23 28)) (Tropic.spot_intro q4 q30 28 q26 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 28)) (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                          (Nat.pow 23 17)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 2))) (Tropic.Lin.plus _ _ _ _ _ q361 _ q365) 0
                                          (@Tropic.checked q4 q30 _ 23 rfl rfl) q369 :)
   have q372 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q355) (Tropic.Step.cmp_link _ q61 _ _ q91 q60)
   have q373 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 28 q26 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) (Classical.byContradiction q371) q372 (Tropic.Mag.twoMark q4 q5)
   have q374 := Tropic.Mag.plus _ _ _ _ q299 _ (Tropic.Mag.plus _ _ _ _ q356 _ q373)
   have q379 := fun (q269 : Tropic.Cmp q4 q61 q24 q7) => have q274 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 24 q24 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) q269 q273 (Tropic.Mag.twoMark q4 q5) :);
     have q275 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 24 q24 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q270 _ q274) (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q276 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q4 q30 24 q24 23 rfl rfl) q275 :); have q375 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q276 _ q289) _ q374 :); have q376 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q4 q30 27 q25 23 rfl rfl) _ q375 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q377 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl)
     (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q376 :); have q378 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 12 q6 23 rfl rfl) q8 q10 _ q377
     (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q378 :)
   have q380 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q4 q30 24 q24 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) (Tropic.Step.cost_ub _ _ q379) q273 (Tropic.Mag.twoMark q4 q32)
   have q381 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q32)
   have q382 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q61 _ _ q91 q60) q381
   have q385 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q23 q9) rfl)
   have q388 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q287)
   have q390 := fun (q383 : ¬Tropic.Cmp q4 q61 q23 q9) => have q384 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) q383 :); have q386 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 19))) q384 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q282 q385) :); have q387 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q30 _ q23 _
     (@Tropic.Lin.radd q4 q30 _ _ q282 q9 _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) q23 _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) (@Tropic.Op.subRow q4 q23 q9))) _ q386 :);
     (Tropic.Lin.finish q4 q30 true q23 true (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 29)) (Tropic.Pack.spot
        (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))))) q387 0
        (@Tropic.checked q4 q30 _ 23 rfl rfl) q388 :)
   have q391 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q30 25 q23 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 19 q9 23 rfl rfl) (Classical.byContradiction q390) (Tropic.Step.cmp_link _ q61 _ _ q288 q60) (Tropic.Mag.twoMark q4 q32)
   have q392 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q268 _ q380) _ (Tropic.Mag.plus _ _ _ _ q382 _ q391)
   have q393 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q30 24 q24 23 rfl rfl) _ q392 (@Tropic.checked q4 q30 _ 23 rfl rfl)
   have q397 := fun (q259 : ¬Tropic.Cmp q4 q16 (Advert.total f) q7) => have q394 := (Tropic.Mag.weak _ _ _ _ _ _ q267 _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (And.left (earnings h)) (Tropic.Step.cmp_z _ _ _ _ q259) q393 :);
     have q395 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ q267 q259 q10 _ q394 (@Tropic.checked q4 q30 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q266 q395) :)
   have q400 := fun (q398 : ¬Tropic.Cmp q4 q16 (Advert.total f + y f - Slot.mu (s f)) q7) => have q399 := (Tropic.Mag.joinOut _ _ _ _ q266 (@Tropic.Mag.forceOut q4 q30 q32 q16 q7 _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _
     (@Tropic.spot_intro q4 q30 30 _ 23 rfl rfl) q398 q10 _ (@Tropic.Mag.weak q4 q30 q32 q23 _ _ (@Tropic.spot_intro q4 q30 30 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.right _ _ (earnings h))
     (@Tropic.Step.cmp_z q4 q16 _ q7 q398) q393) (@Tropic.checked q4 q30 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q399 :)
   have q401 := @And.intro (Scale.Mod Ceiling (Advert.total f)) (Scale.Mod Ceiling (earn f)) (Classical.byContradiction q397) (Classical.byContradiction q400)
   have q406 := fun (q1 : ¬(Slot.Mod Ceiling (s f) ∧ Scale.Mod Ceiling (y f) ∧ Scale.Mod Ceiling (Advert.total f) ∧ Scale.Mod Ceiling (earn f))) => have q403 := (fun (q223 : Tropic.Cmp q4 q16 (y f) q7) => have q402 := (@And.intro
     (Slot.Mod Ceiling (s f)) _ q258 (@And.intro (Scale.Mod Ceiling (y f)) _ q223 q401) :); (q1 q402 :) :); have q404 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q30 9
     (y f) 23 rfl rfl) q403 q10 _ (@Tropic.Mag.weak q4 q30 _ _ _ _ (Tropic.spot_intro q4 q30 9 (y f) 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q30 1 q7 23 rfl rfl) (@And.right _ _ (@regional z f h)) (@Tropic.Step.cmp_z q4 q16 _ q7 q403) q232)
     (@Tropic.checked q4 q30 _ 23 rfl rfl) :); have q405 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q404) q236 :); (Tropic.Mag.finish _ _ q405 :)
   exact Classical.byContradiction q406)

end Advert

end OAI.NumberTheory.EllipticRank.Casting
