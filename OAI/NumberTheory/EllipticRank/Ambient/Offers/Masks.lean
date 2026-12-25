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

def Ready (t : ℝˢ) := Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × ℝ) (fun ρ => ∃ d, Flyer.room (delta% (delta% ρ.1).2) d (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) t)
def clear := Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => (delta% ρ.2).A = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery)
  (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f)

variable [z.OffBook] [PrismAPI] {f}

theorem free (fit : f.Fit) (a : f.clear) : f.Stock f.total 0 := by
  have b : f.Backed (z.rods * f.vsum) 0 := by
    have g := z.score
    (suffices q0 : ∀ (P : Production), Score (Gate.Theater.P (Scenery.theater P.toScenery)) P.K0 → ∀ {f : Flyer P.toScenery}, f.A = 0 → Flyer.Backed f (Scenery.rods P.toScenery * ∑ j, Flyer.u f j) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q18 := @instMulHy._proof_1 ℝ Real.instMul (Playhouse.rods z) (vsum f)
        have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q37 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q35 := (fun (q6 : Reidx q4.stage) (q7 : ∀ (i : ShelfModel.Sample), Score (Gate.Theater.P (Scenery.theater (q2 (q4.run (q6.run i))).toScenery)) (q2 (q4.run (q6.run i))).K0) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Flyer ρ.2.toScenery) _ _ q8 :); have q33 := (fun (q10 : Reidx q6.stage) (q11 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q6.run (q10.run i)))).toScenery) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _
          (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) :); have q14 := (Transfer.Prog.models_push _
          (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q11 q13 q12 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.A = 0) _ _ q14 :); have q32 := (fun (q16 : Reidx q10.stage) (q17 : ∀ (i : ShelfModel.Sample), (q11
          (q16.run i)).A = 0) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.rods._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q4) q6) q10) q16)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Playhouse.rods z) _ (fun i => Scenery.rods (q2 (q4.run (q6.run (q10.run (q16.run i))))).toScenery)
          (@Transfer.Prog.models_empty q16.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@vsum._proof_1 z f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
          (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q16)) (@Rep.reidx _ _ _ f q11 q12 q16)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (vsum f) _ (fun i => ∑ j, Flyer.u (q11 (q16.run i)) j) q20 q21 :); have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q16 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q10.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _
          (fun i => q11 (q16.run i)) q24 (Rep.reidx q12 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Playhouse.rods z * vsum f) _ (fun i => Scenery.rods (q2 (q4.run (q6.run (q10.run
          (q16.run i))))).toScenery * ∑ j, Flyer.u (q11 (q16.run i)) j) q25 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q26
          (@Transfer.tr_std q16.stage ℝ 0) :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Backed ρ.1.1.2 ρ.1.2 ρ.2) _ _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 _ (q7 (q10.run (q16.run q29))) (q17 q29) :);
          have q31 := (Transfer.finish (Backed f (Playhouse.rods z * vsum f) 0) _ q28 q30 :); (Transfer.doneBase q16.stage _ q31 :) :); (Transfer.dischargeProof _ _ _ a _ q15 q32 :) :); (Transfer.discharge _ _
          (Playhouse.Adverts z) _ _ q9 q33 :) :); (Transfer.dischargeProof _ _ _ g _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q35 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q39 :)
        exact Transfer.doneClose _ _ q41); clear f free fit a g; intro P g f a)
    have := g.laws
    exact f.cube_back a
  refine stock fit b fit.normal.2.2.1 (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                           have q6 := fun (q1 : ¬Scale.Mod Ceiling 0) => Tropic.Step.cmp_z q3 (Scale.v Ceiling) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                           exact Classical.byContradiction q6)) ?_ ?_
  · rw [z.unit_par]; exact f.units.1.symm.le
  · rw [zero_div]; (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                    have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                    let q5 : (Obj.El (fixed ℝ)) := max (0 - 0) 0
                    let q6 := Tropic.Op.sub q3 q5 (0 - 0)
                    let q7 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q3) (Tropic.fork q3 2 (fun h => q6) (Tropic.fork q3 3 (fun h => q5) fun h =>
                      Tropic.Op.sub q3 q5 (Tropic.Step.zero q3))) }
                    have q8 := Tropic.spot_intro q3 q7 1 (Tropic.Step.zero q3) 13 rfl rfl
                    have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 0 (0 - 0) 13 rfl rfl) _ _ q8 _ _ q8 q4
                    have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 2 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q7 0 (0 - 0) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q7 3 q5 13 rfl rfl) (Tropic.Op.subRow q3 q5 (0 - 0))
                    have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                    let q14 := Tropic.Step.one q3
                    have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                    have q17 := @Iff.mp _ (¬Tropic.Cmp q3 (Ej 0) (Ej 50) q14) (@Iff.refl _) q16
                    have q18 := Tropic.Step.cmp_link q3 (Scale.v (EjS 50)) (Ej 50) q14 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17)
                    have q21 := Tropic.Lin.rzPlus _ _ _ q9 _ (@Tropic.Lin.rzPlus q3 q7 _ (@Tropic.Lin.rzNeg q3 q7 _ q10) _ (@Tropic.Lin.radd q3 q7 _ _ (@Tropic.spot_intro q3 q7 4 _ 13 rfl rfl) _ _ q8 q5 _
                      (Tropic.spot_intro q3 q7 3 q5 13 rfl rfl) (@Tropic.Op.subRow q3 q5 _)))
                    have q22 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                    have q23 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q8 (Tropic.Step.of_zero _ _ true q22)
                    have q24 := Tropic.spot_intro q3 q7 4 (Tropic.Op.sub q3 q5 (Tropic.Step.zero q3)) 13 rfl rfl
                    have q33 := fun (q20 : ¬Tropic.Good q3 false false q6) => have q25 := (Tropic.Op.maxComp q3 (0 - 0) (Tropic.Step.zero q3) q20 :); have q26 := (Tropic.Step.of_zero _ (Tropic.Op.sub q3 q5
                      (Tropic.Step.zero q3)) true q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                      (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q26) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) _ q27 :); have q31 := (fun (q29 : Tropic.Good q3 true true q6) =>
                      have q30 := (Tropic.Step.sign_zero _ q6 (Tropic.Op.maxX q3 (0 - 0) (Tropic.Step.zero q3)) q29 :); (q20 q30 :) :);
                      (Tropic.Lin.finish q3 q7 true q6 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q3 q7 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                         (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q28 0 (@Tropic.checked q3 q7 _ 13 rfl rfl) q31 :)
                    have q39 := fun (q1 : ¬AlmostLE (Scale.v Ceiling) 0 0) => have q15 := (fun (q13 : ¬Tropic.Cmp q3 (Scale.v Ceiling) q14 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q19 := (Tropic.Step.cmp_link _ _ _ _
                      (Classical.byContradiction q15) q18 :); have q35 := (fun (q12 : Tropic.Cmp q3 (Tropic.Step.two q3) q5 q6) => Tropic.Step.cmp_link _ _ _ _ q12 q19 (Classical.byContradiction q33) :);
                      have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q7 2 q6 13 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q11) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 13 2))) q36 :); (Tropic.Lin.finish q3 q7 false q5 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q37 0
                                                  (@Tropic.checked q3 q7 _ 13 rfl rfl) q19 :)
                    exact Classical.byContradiction q39)

theorem mask (fit : f.Fit) {t : ℝˢ} (ready : f.Ready t) (size : StageSize.R.Mod t) :
    f.Stock f.earn (f.fare t) := by
  have b : f.Backed (z.rods * f.entry) (z.rods * f.due t) := by
    have g := z.score
    have m := z.order_pos f.s
    have n := z.wax.1
    (suffices q0 : ∀ (P : Production), (Score (Gate.Theater.P (Scenery.theater P.toScenery)) P.K0) → ∀ {x14 : Flyer P.toScenery}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Stamp.m x14.s P.dial.n)) → (@LE.le ℝ _ 1 (Nat.cast
       (Scenery.N P.toScenery))) → ∀ {t : ℝ}, (∃ d, Flyer.room x14 d t) → Flyer.Backed x14 (Scenery.rods P.toScenery * Flyer.entry x14) (Scenery.rods P.toScenery * Flyer.due x14 t) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q28 := fixed ℝ
        let q45 := Playhouse.rods z
        have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q70 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q68 := (fun (q6 : Reidx q4.stage) (q7 : ∀ (i : ShelfModel.Sample), Score (Gate.Theater.P (Scenery.theater (q2 (q4.run (q6.run i))).toScenery)) (q2 (q4.run (q6.run i))).K0) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Flyer ρ.2.toScenery) _ _ q8 :); have q66 := (fun (q10 : Reidx q6.stage) (q11 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q6.run (q10.run i)))).toScenery) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage ℕ 0) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run
          (q6.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
          (Playhouse.Adverts z) _ f _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q11 i).s)
          (@Transfer.Prog.models_empty q10.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage)
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _
          (fun i => (q2 (q4.run (q6.run (q10.run i)))).toScenery) (@Transfer.Prog.models_empty q10.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q20 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q4.run (q6.run (q10.run i)))).dial.n) q17 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (s f)
          (Playhouse.n z)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Slot.m (s f) (Playhouse.n z)) _ (fun i => Stamp.m (q11 i).s (q2 (q4.run (q6.run (q10.run i)))).dial.n) q13 q23 :);
          have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q65 := (fun (q26 : Reidx q10.stage) (q27 : ∀ (i : ShelfModel.Sample), 0 < Stamp.m (q11 (q26.run i)).s (q2 (q4.run (q6.run (q10.run
          (q26.run i))))).dial.n) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage ℝ 1) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
          (Playhouse.fader._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q26)) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (Playhouse.fader z) _ (fun i => Nat.cast (Scenery.N (q2 (q4.run (q6.run (q10.run (q26.run i))))).toScenery)) q29 q30 :); have q32 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q64 := (fun (q33 : Reidx q26.stage) (q34 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (Scenery.N (q2 (q4.run (q6.run (q10.run (q26.run (q33.run i)))))).toScenery))) =>
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q10.run (q26.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _
          (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q26) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q11 (q26.run (q33.run i))) q37
          (Rep.reidx (@Rep.reidx _ _ _ f q11 q12 q26) q33) :); have q62 := (fun (q35 : ShelfModel.Sample → ℝ) (q36 : Rep q33.stage t q35) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ t _ q35 q38 q36 :);
          have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ d, Flyer.room ρ.1.2 d ρ.2) _ _ q39 :); have q61 := (fun (q41 : Reidx q33.stage) (q42 : ∀ (i : ShelfModel.Sample), ∃ d, Flyer.room (q11 (q26.run (q33.run (q41.run i)))) d (q35
          (q41.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q10.run (q26.run (q33.run (q41.run i))))))) (@Transfer.Prog.models_empty q41.stage)
          (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q26) q33) q41) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
          (Playhouse.Adverts z) _ f _ (fun i => q11 (q26.run (q33.run (q41.run i)))) q43 (@Rep.reidx _ _ _ f _ (Rep.reidx (@Rep.reidx _ _ _ f q11 q12 q26) q33) q41) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
          (Playhouse.rods._proof_1 z) _ q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q45 _ (fun i => Scenery.rods (q2 (q4.run (q6.run (q10.run (q26.run (q33.run (q41.run i))))))).toScenery)
          (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@entry._proof_1 z f) _ q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (entry f) _ (fun i => Flyer.entry (q11
          (q26.run (q33.run (q41.run i))))) q47 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q45 (entry f)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (q45 * entry f) _
          (fun i => Scenery.rods (q2 (q4.run (q6.run (q10.run (q26.run (q33.run (q41.run i))))))).toScenery * Flyer.entry (q11 (q26.run (q33.run (q41.run i))))) q44 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
          (@due._proof_1 z f t) _ (@Transfer.Prog.models_push _ _ _ q28 _ t _ _ q44 (@Rep.reidx _ q28 _ t q35 q36 q41)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (due f t) _ (fun i => Flyer.due (q11 (q26.run (q33.run
          (q41.run i)))) (q35 (q41.run i))) q47 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q45 (due f t)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (q45 * due f t) _
          (fun i => Scenery.rods (q2 (q4.run (q6.run (q10.run (q26.run (q33.run (q41.run i))))))).toScenery * Flyer.due (q11 (q26.run (q33.run (q41.run i)))) (q35 (q41.run i))) q51 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Flyer.Backed ρ.1.1.2 ρ.1.2 ρ.2) _ _ q55 :); have q59 := (fun (q57 : ShelfModel.Sample) => q0 _ (q7 (q10.run (q26.run (q33.run (q41.run q57))))) (q27 (q33.run (q41.run q57))) (q34 (q41.run q57)) (q42 q57) :);
          have q60 := (Transfer.finish (Backed f (q45 * entry f) (q45 * due f t)) _ q56 q59 :); (Transfer.doneBase q41.stage _ q60 :) :); (Transfer.dischargeProof _ _ _ ready _ q40 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q33.stage Type ℝ) q62 :) :); (Transfer.dischargeProof _ _ _ n _ q32 q64 :) :); (Transfer.dischargeProof _ _ _ m _ q25 q65 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ q9 q66 :) :);
          (Transfer.dischargeProof _ _ _ g _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q68 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q72 :)
        exact Transfer.doneClose _ _ q74); clear f mask fit t ready size g m n; intro P g f m n t ready)
    have := g.laws
    obtain ⟨d,hd⟩ := ready
    exact f.generic_back g.packets m n hd
  refine stock fit b fit.normal.2.2.2 (by (set_option backward.isDefEq.respectTransparency false in
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Q 300000000
                                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q4 q5 true q2)
                                           let q8 := Tropic.Step.one q4
                                           have q9 := Tropic.Step.cmp_link q4 (Scale.v StageSize.R) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                           have q10 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                           let q11 := Ej 0
                                           have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Ej 50) q8) (@Iff.refl _) q10
                                           let q13 := Tropic.Step.cost q4 (Scale.v StageSize.R)
                                           let q14 := Scale.v (EjS 50)
                                           let q15 := Tropic.Step.cost q4 q14
                                           let q16 := Scale.v Ceiling
                                           let q17 := Tropic.Op.sub q4 2 q16
                                           let q18 := Q 510000000
                                           let q19 := Tropic.Op.inv q4 2
                                           let q20 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q13) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                              Scale.v StageSize.R) fun h => q15)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q16) fun h => q16) (Tropic.fork q4 6 (fun h => q14)
                                                                              (Tropic.fork q4 7 (fun h => q17) fun h => Ej 50)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => t * Slot.nu
                                             (s f) + Playhouse.coeff z * Slot.self (s f) + Slot.t (s f) * Slot.nu (s f) * (factor f * (NF.rd (Playhouse.k z) / 2))) fun h => q18) (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4 q11)
                                             (Tropic.fork q4 12 (fun h => q11) fun h => 2))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => q19) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.R)) (Tropic.fork q4 16 (fun h =>
                                             Tropic.Op.sub q4 q11 (Ej 50)) (Tropic.fork q4 17 (fun h => Tropic.Op.sub q4 q11 q18) fun h => Tropic.Op.sub q4 q16 q14)))) }
                                           have q21 := Tropic.spot_intro q4 q20 4 (Tropic.Step.cost q4 q16) 23 rfl rfl
                                           have q22 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q16) q5)
                                           have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
                                           have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q20 13 2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                           have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.rscale q4 q20 q19 _ (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) 2 1
                                             (@Tropic.Op.scaleInv q4 _ 0 1 (Tropic.Op.castRow q4 2)))) 2
                                           have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 7 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 5 q16 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 13 2 23 rfl rfl)
                                             (Tropic.Op.subRow q4 2 q16)
                                           have q28 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
                                           have q30 := @Iff.mp _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 2 q16) (Scale.two_le Ceiling)
                                           have q31 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q4 q20 7 q17 23 rfl rfl) q30
                                           have q34 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                           have q36 := fun (q24 : ¬Tropic.Promo q4 true q19 q16) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 5 q16 23 rfl rfl) q24 :); have q32 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
                                             (Tropic.Lin.ofZero _ _ true q19 _ q28) _ q32 :); (Tropic.Lin.finish q4 q20 true q19 true (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 23 14)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1)))) 2) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) q33 3
                                                                                                 (@Tropic.checked q4 q20 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q34) :)
                                           have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
                                           have q40 := fun (q38 : Tropic.Good q4 false false q19) => Tropic.Op.scalePos _ _ _ _ q34 (Tropic.Step.of_zero _ _ true q38)
                                           let q41 := Tropic.Step.two q4
                                           have q42 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q16) q5)
                                           have q43 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q20 5 q16 23 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q4 q16) (Tropic.Step.cmp_link _ q41 _ _ q37 q40) q42
                                           have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q21 q23) _ q43
                                           have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl)
                                           have q47 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q46)
                                           have q50 := fun (q48 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q48)
                                           have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 16 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 23 rfl rfl) q11 _
                                             (@Tropic.spot_intro q4 q20 12 q11 23 rfl rfl) (@Tropic.Op.subRow q4 q11 _)) _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 17 _ 23 rfl rfl) q18 _
                                             (Tropic.spot_intro q4 q20 10 q18 23 rfl rfl) q11 _ (@Tropic.spot_intro q4 q20 12 q11 23 rfl rfl) (@Tropic.Op.subRow q4 q11 q18)))
                                           have q58 := Tropic.spot_intro q4 q20 16 (Tropic.Op.sub q4 q11 (Ej 50)) 23 rfl rfl
                                           have q59 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q11 (Ej 50))) (Tropic.Op.leSub q4 q11 (Ej 50)) (@And.left _ _ (@Ej_trigger _))
                                           have q60 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q11 q18)) (Tropic.Op.eqSub q4 q11 q18) (And.left (And.right (Ej_trigger 0)))
                                           have q61 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q20 17 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q60)
                                           have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q58 q59) (Tropic.Pack.spot (Nat.pow 23 17)) q61
                                           have q64 := fun (q54 : ¬Tropic.Promo q4 true q18 (Ej 50)) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 23 rfl rfl) q54 :);
                                             have q57 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q56 :);
                                             (Tropic.Lin.finish q4 q20 true q18 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q4 q20 10 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q62) 0
                                                (@Tropic.checked q4 q20 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q18) (@And.left _ _ (@Q_large _))) :)
                                           have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
                                           have q66 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 510000000 rfl
                                           have q67 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q18 q8) (@Iff.refl _) (Q_gap q66)
                                           have q68 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q20 10 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 23 rfl rfl) q65 (Tropic.Step.cmp_z _ _ _ _ q67)
                                             (Tropic.Mag.twoMark q4 q5)
                                           have q69 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 10)))))) 23 rfl rfl
                                           have q71 := fun (q45 : Tropic.Cmp q4 q41 q15 q8) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) q45 q50
                                             (Tropic.Mag.twoMark q4 q5) :); have q52 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q20 3 q15 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q51)
                                             (@Tropic.checked q4 q20 _ 23 rfl rfl) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) (@And.right _ _
                                             (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q52 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q20 10 q18 23 rfl rfl) q67 q9 _ (Tropic.Mag.plus _ _ _ _ q53 _ q68) q69 :); (Tropic.Mag.finish _ _ q70 :)
                                           have q72 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q20 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 6 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q71) q50 q42
                                           have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ q27) _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 18 _ 23 rfl rfl) q14 _
                                             (Tropic.spot_intro q4 q20 6 q14 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q20 5 q16 23 rfl rfl) (@Tropic.Op.subRow q4 q16 q14)))
                                           have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q20 _ (@Tropic.Lin.rzNeg q4 q20 _ q25) _ (@Tropic.Lin.rzTimes q4 q20 _ (@Tropic.Lin.rscale q4 q20 q19 _
                                             (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) 2 1 q34) 2)) _ q74
                                           have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q20 _ q25 _ q26) _ (@Tropic.Lin.rzPlus q4 q20 _ q27 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 18 _ 23 rfl rfl) q14 _
                                             (Tropic.spot_intro q4 q20 6 q14 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q20 5 q16 23 rfl rfl) (@Tropic.Op.subRow q4 q16 q14)))
                                           have q79 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q31
                                           have q81 := Tropic.spot_intro q4 q20 18 (Tropic.Op.sub q4 q16 q14) 23 rfl rfl
                                           have q82 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q16 q14) rfl)
                                           have q85 := fun (q77 : ¬Tropic.Promo q4 true q19 q14) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 6 q14 23 rfl rfl) q77 :); have q83 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q81 q82) :);
                                             (Tropic.Lin.finish q4 q20 true q19 true (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q83) 3
                                                (@Tropic.checked q4 q20 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q34) :)
                                           have q86 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q85)
                                           have q93 := Tropic.spot_intro q4 q20 2 (Scale.v StageSize.R) 23 rfl rfl
                                           have q95 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q46)
                                           have q98 := fun (q96 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q96)
                                           have q106 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzPlus q4 q20 _ q26 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 15 _ 23 rfl rfl) _ _ q93 _ _
                                             (Tropic.spot_intro q4 q20 13 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                           have q107 := Tropic.spot_intro q4 q20 15 (Tropic.Op.sub q4 2 (Scale.v StageSize.R)) 23 rfl rfl
                                           have q108 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v StageSize.R))) (Tropic.Op.leSub q4 2 (Scale.v StageSize.R)) (Scale.two_le (QS 300000000))
                                           have q112 := fun (q105 : ¬Tropic.Promo q4 true q19 (Scale.v StageSize.R)) => have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))
                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q93 q105) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q107 q108) :); have q110 := (Tropic.Lin.plus _ _ _ _ _
                                             (Tropic.Lin.ofZero _ _ true q19 _ q106) _ q109 :); (Tropic.Lin.finish q4 q20 true q19 true (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                   (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                   (Tropic.Pack.spot (Nat.pow 23 14)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1)))) 2) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 23 15))))) q110 3 (@Tropic.checked q4 q20 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q34) :)
                                           have q113 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112)
                                           have q114 := Tropic.Mag.weak _ _ _ _ _ _ q93 _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q41 _ _ q113 q40)
                                             (@Tropic.Mag.rightMark q4 _ _ q5 q22)
                                           have q120 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 17 _ 23 rfl rfl) q18 _
                                             (Tropic.spot_intro q4 q20 10 q18 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q20 12 q11 23 rfl rfl) (@Tropic.Op.subRow q4 q11 q18)))
                                           have q124 := fun (q119 : ¬Tropic.Promo q4 true q18 q11) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 12 q11 23 rfl rfl) q119 :);
                                             have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q121 (Tropic.Pack.spot (Nat.pow 23 17)) q61 :);
                                             (Tropic.Lin.finish q4 q20 true q18 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q4 q20 10 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 12))) (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q122) 0 (@Tropic.checked q4 q20 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q18) (@And.left _ _
                                             (@Q_large _))) :)
                                           have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                                           have q126 := Tropic.Step.cmp_link _ q41 _ _ q125 (Tropic.Step.cmp_z _ _ _ _ q67)
                                           have q127 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q20 12 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 11 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q11) q126 q42
                                           have q128 := Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.weak q4 q20 _ q41 q18 _ (Tropic.spot_intro q4 q20 10 q18 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q20 12 q11 23 rfl rfl) q125
                                             (Tropic.Step.cmp_z _ _ _ _ q67) q42)
                                           have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q20 _ _ (@Tropic.Mag.ofUnit q4 q20 _ _ q46) _ (@Tropic.Mag.marked q4 q20 _ q11 _ (@Tropic.spot_intro q4 q20 11 _ 23 rfl rfl)
                                             (@Tropic.Mag.leftMark q4 _ q11 q16 (Tropic.Mag.leftMark _ _ _ _ q22)))) _ q128
                                           have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 10 q18 23 rfl rfl) q67 q9 _ q129 (@Tropic.checked q4 q20 _ 23 rfl rfl)
                                           have q137 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q16 q14) rfl)
                                           have q139 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q85)
                                           have q147 := fun (q145 : ¬Tropic.Good q4 true false q19) => Tropic.Op.scalePos _ _ _ _ q34 (Tropic.Step.sign_cover _ _ q145)
                                           have q148 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) (Classical.byContradiction q147)
                                           have q149 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q148 4
                                           have q162 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) 23 rfl rfl
                                           have q165 := fun (q1 : ¬Scale.Mod Ceiling (fare f t)) => have q103 := (fun (q94 : Tropic.Cmp q4 q41 q13 q8) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q20 0 q13 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) q94 q98 (Tropic.Mag.twoMark q4 q16) :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q20 0 q13 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q95 _ q99) (@Tropic.checked q4 q20 _ 23 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (@Tropic.spot_intro q4 q20 9 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) (Fit.mild fit size) (@Tropic.Step.cmp_z q4 q16 _ q8 q1) q100 :);
                                             have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 9 _ 23 rfl rfl) q1 q9 _ q101 (@Tropic.checked q4 q20 _ 23 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ q102 :) :); have q104 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q20 0 q13 23 rfl rfl) _ _ q93 (Tropic.Step.cost_ub _ _ q103) q98 q42 :);
                                             have q115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q20 _ _ (Tropic.Mag.negUnit _ _ _ q46)) _ (Tropic.Mag.plus _ _ _ _ q104 _ q114) :); have q116 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q20 0 q13 23 rfl rfl) _ q115 (@Tropic.checked q4 q20 _ 23 rfl rfl) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q20 9 _ 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) (Fit.mild fit size) (@Tropic.Step.cmp_z q4 q16 _ q8 q1) q116 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 9 _ 23 rfl rfl) q1 q9 _ q117 (@Tropic.checked q4 q20 _ 23 rfl rfl) :); have q132 := (fun
                                             (q76 : Tropic.Cmp q4 q41 q14 q19) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) q76
                                             (Tropic.Step.cmp_link _ q41 _ _ q86 q40) q42 :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q20 _ q41 q19 _ (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) q16 _
                                             (Tropic.spot_intro q4 q20 5 q16 23 rfl rfl) q37 q40 q42) _ q87 :); have q89 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q72 _ q88) :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q20 3 q15 23 rfl rfl) _ q89 (@Tropic.checked q4 q20 _ 23 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q90 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 23 rfl rfl) q12 q9 _ q91 (@Tropic.checked q4 q20 _ 23 rfl rfl) :); have q131 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q92 q118) q130 :); (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 14 q19 23 rfl rfl) q132 :);
                                             have q134 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q133 4 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q75) _ q134 :);
                                             have q141 := (fun (q73 : ¬Tropic.Cmp q4 q41 q14 q17) => have q136 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q20 7 q17 23 rfl rfl) q73 :);
                                             have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q136 (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q81 q137) :);
                                             (Tropic.Lin.finish q4 q20 true q14 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q4 q20 6 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))) (Tropic.Pack.times
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.swap
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.times
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) 4)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 18)))) (Tropic.Lin.plus _ _ _ _ _ q135 _ q138) 0
                                             (@Tropic.checked q4 q20 _ 23 rfl rfl) q139 :) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 7 q17 23 rfl rfl)
                                             (Classical.byContradiction q141) (Tropic.Step.cmp_link _ q41 _ _ q86 q40) q42 :); have q154 := (fun (q152 : Tropic.Good q4 true false q17) => Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q141) (Tropic.Step.cmp_link _ q41 _ _ q86 q40) (Tropic.Step.sign_zero _ _ q152 q30) :); have q156 := (fun (q143 : ¬Tropic.Cmp q4 q41 q17 q16) =>
                                             have q144 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 5 q16 23 rfl rfl) q143 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 5))) q144 _ q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q20 _ q17 _ q28) _ q150 :); (Tropic.Lin.finish q4 q20 true q17 false (Tropic.Pack.spot
                                             (Nat.pow 23 7)) (Tropic.spot_intro q4 q20 7 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 2)
                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 4))) q151 0
                                             (@Tropic.checked q4 q20 _ 23 rfl rfl) q154 :) :); have q157 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q141) (Tropic.Step.cmp_link _ q41 _ _ q86 q40) :);
                                             have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 7 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 5 q16 23 rfl rfl) (Classical.byContradiction q156) q157 q42 :);
                                             have q159 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q142 _ q158) :); have q160 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 23 rfl rfl) _
                                             (Tropic.Mag.plus _ _ _ _ q44 _ q159) (@Tropic.checked q4 q20 _ 23 rfl rfl) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q12) q160 :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q20 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 23 rfl rfl) q12 q9 _ q161 q162 :); have q164 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q163 q118) q130 :); (Tropic.Mag.finish _ _ q164 :)
                                           exact Classical.byContradiction q165)) ?_ ?_
  · rw [z.unit_par]; exact fit.entry.symm.le
  · rw [z.unit_rent]; exact (fit.due (by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Q 300000000
                                          have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                            (Tropic.Step.of_zero q4 q5 true q2)
                                          let q8 := Tropic.Step.one q4
                                          have q9 := Tropic.Step.cmp_link q4 (Scale.v StageSize.R) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                          have q10 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                          let q11 := Ej 0
                                          have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Ej 50) q8) (@Iff.refl _) q10
                                          let q13 := Tropic.Step.cost q4 (Scale.v StageSize.R)
                                          let q14 := Scale.v (EjS 50)
                                          let q15 := Tropic.Step.cost q4 q14
                                          let q16 := Scale.v Ceiling
                                          have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q18 := Tropic.Op.sub q4 2 q16
                                          let q19 := Q 510000000
                                          let q20 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q13) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                             Scale.v StageSize.R) fun h => q15)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q16) fun h => q16) (Tropic.fork q4 6 (fun h => q14)
                                                                             (Tropic.fork q4 7 (fun h => q18) fun h => Ej 50)))) (Tropic.fork q4 12 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => t) fun h => q19) (Tropic.fork q4 11 (fun h =>
                                            Tropic.Step.cost q4 q11) fun h => q11)) (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v StageSize.R)) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 q11
                                            (Ej 50)) (Tropic.fork q4 16 (fun h => Tropic.Op.sub q4 q11 q19) fun h => Tropic.Op.sub q4 q16 q14)))) }
                                          have q21 := Tropic.spot_intro q4 q20 4 (Tropic.Step.cost q4 q16) 15 rfl rfl
                                          have q22 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q16) q5)
                                          have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
                                          have q25 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q20 _ (@Tropic.Lin.rscale q4 q20 _ _ (@Tropic.spot_intro q4 q20 13 _ 15 rfl rfl) q8 _
                                            (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q20 q18 _ (@Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) q16 _
                                            (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 13 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ q16)))
                                          have q27 := @Iff.mp _ (Tropic.Good q4 true true q18) (Tropic.Op.leSub q4 2 q16) (Scale.two_le Ceiling)
                                          have q28 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) q27
                                          have q31 := fun (q24 : ¬Tropic.Promo q4 true q8 q16) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) q24 :); have q29 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q28 :);
                                            (Tropic.Lin.finish q4 q20 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                               (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 1 (@Tropic.checked q4 q20 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                          have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                          let q33 := Tropic.Step.two q4
                                          have q34 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q16) q5)
                                          have q35 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q4 q16) (Tropic.Step.cmp_link _ q33 _ _ q32 q9) q34
                                          have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q21 q23) _ q35
                                          have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl)
                                          have q39 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q38)
                                          have q42 := fun (q40 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
                                          have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 15 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 15 rfl rfl) q11 _
                                            (@Tropic.spot_intro q4 q20 12 q11 15 rfl rfl) (@Tropic.Op.subRow q4 q11 _)) _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 16 _ 15 rfl rfl) q19 _
                                            (Tropic.spot_intro q4 q20 10 q19 15 rfl rfl) q11 _ (@Tropic.spot_intro q4 q20 12 q11 15 rfl rfl) (@Tropic.Op.subRow q4 q11 q19)))
                                          have q50 := Tropic.spot_intro q4 q20 15 (Tropic.Op.sub q4 q11 (Ej 50)) 15 rfl rfl
                                          have q51 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q11 (Ej 50))) (Tropic.Op.leSub q4 q11 (Ej 50)) (@And.left _ _ (@Ej_trigger _))
                                          have q52 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q11 q19)) (Tropic.Op.eqSub q4 q11 q19) (And.left (And.right (Ej_trigger 0)))
                                          have q53 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q4 q20 16 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q52)
                                          have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q50 q51) (Tropic.Pack.spot (Nat.pow 15 16)) q53
                                          have q56 := fun (q46 : ¬Tropic.Promo q4 true q19 (Ej 50)) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 15 rfl rfl) q46 :);
                                            have q49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q48 :);
                                            (Tropic.Lin.finish q4 q20 true q19 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q4 q20 10 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.spot (Nat.pow 15 16)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q54) 0
                                               (@Tropic.checked q4 q20 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q19) (@And.left _ _ (@Q_large _))) :)
                                          have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                          have q58 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 510000000 rfl
                                          have q59 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q19 q8) (@Iff.refl _) (Q_gap q58)
                                          have q60 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q20 10 q19 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 15 rfl rfl) q57 (Tropic.Step.cmp_z _ _ _ _ q59)
                                            (Tropic.Mag.twoMark q4 q5)
                                          have q61 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 15 10)))))) 15 rfl rfl
                                          have q63 := fun (q37 : Tropic.Cmp q4 q33 q15 q8) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) q37 q42
                                            (Tropic.Mag.twoMark q4 q5) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q20 3 q15 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q39 _ q43)
                                            (@Tropic.checked q4 q20 _ 15 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) (@And.right _ _
                                            (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q44 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) _ _
                                            (Tropic.spot_intro q4 q20 10 q19 15 rfl rfl) q59 q9 _ (Tropic.Mag.plus _ _ _ _ q45 _ q60) q61 :); (Tropic.Mag.finish _ _ q62 :)
                                          have q64 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q20 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 6 q14 15 rfl rfl) (Tropic.Step.cost_ub _ _ q63) q42 q34
                                          have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 q18 _ (Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) q16 _ (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 q20 13 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ q16))) _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 17 _ 15 rfl rfl) q14 _
                                            (Tropic.spot_intro q4 q20 6 q14 15 rfl rfl) q16 _ (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) (@Tropic.Op.subRow q4 q16 q14)))
                                          have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.rscale q4 q20 _ _ (@Tropic.spot_intro q4 q20 13 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) 1 2
                                            (@Tropic.Op.castRow q4 2))) _ q66
                                          have q69 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q38)
                                          have q70 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q20 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 6 q14 15 rfl rfl) (Tropic.Step.cost_ub _ _ q63) q42 (Tropic.Mag.twoMark q4 q11)
                                          have q72 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q20 13 2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                          have q73 := Tropic.Lin.rzPlus _ _ _ q72 _ (@Tropic.Lin.rzPlus q4 q20 _ (@Tropic.Lin.radd q4 q20 q18 _ (Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) q16 _
                                            (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 13 2 15 rfl rfl) (@Tropic.Op.subRow q4 _ q16)) _ (@Tropic.Lin.radd q4 q20 _ _
                                            (@Tropic.spot_intro q4 q20 17 _ 15 rfl rfl) q14 _ (Tropic.spot_intro q4 q20 6 q14 15 rfl rfl) q16 _ (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) (@Tropic.Op.subRow q4 q16 q14)))
                                          have q74 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q28
                                          have q76 := Tropic.spot_intro q4 q20 17 (Tropic.Op.sub q4 q16 q14) 15 rfl rfl
                                          have q77 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q16 q14) rfl)
                                          have q80 := fun (q71 : ¬Tropic.Promo q4 true q8 q14) => have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 6 q14 15 rfl rfl) q71 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q76 q77) :);
                                            (Tropic.Lin.finish q4 q20 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q78) 1 (@Tropic.checked q4 q20 _ 15 rfl rfl)
                                               (Tropic.Step.pos_one q4) :)
                                          have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
                                          have q87 := fun (q68 : Tropic.Cmp q4 q33 q14 q8) => have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 6 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) q68
                                            (Tropic.Step.cmp_link _ q33 _ _ q81 q9) (Tropic.Mag.twoMark q4 q11) :); have q83 := (Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q70 _ q82) :);
                                            have q84 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q20 3 q15 15 rfl rfl) _ q83 (@Tropic.checked q4 q20 _ 15 rfl rfl) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _
                                            (Tropic.spot_intro q4 q20 8 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q84 :);
                                            have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 15 rfl rfl) q12 q9 _ q85 (@Tropic.checked q4 q20 _ 15 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ q86 :)
                                          have q88 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) q87
                                          have q89 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q88 2
                                          have q90 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q67) _ q89
                                          have q92 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q16 q14) rfl)
                                          have q94 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80)
                                          have q96 := fun (q65 : ¬Tropic.Cmp q4 q33 q14 q18) => have q91 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) q65 :); have q93 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.spot (Nat.pow 15 7)) q91 (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q76 q92) :);
                                            (Tropic.Lin.finish q4 q20 true q14 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q20 6 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.times
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q93) 0
                                               (@Tropic.checked q4 q20 _ 15 rfl rfl) q94 :)
                                          have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 6 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) (Classical.byContradiction q96)
                                            (Tropic.Step.cmp_link _ q33 _ _ q81 q9) q34
                                          have q99 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q4 q20 _ q72 _ (@Tropic.Lin.radd q4 q20 q18 _ (Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) q16 _
                                            (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 13 2 15 rfl rfl) (@Tropic.Op.subRow q4 _ q16)))
                                          have q102 := fun (q100 : ¬Tropic.Good q4 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q100)
                                          have q103 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) (Classical.byContradiction q102)
                                          have q104 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q103 2
                                          have q109 := fun (q107 : Tropic.Good q4 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) (Tropic.Step.cmp_link _ q33 _ _ q81 q9) (Tropic.Step.sign_zero _ _ q107 q27)
                                          have q111 := fun (q98 : ¬Tropic.Cmp q4 q33 q18 q16) => have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) q98 :);
                                            have q106 := (Tropic.Lin.plus _ _ _ _ _ q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q105 :);
                                            (Tropic.Lin.finish q4 q20 true q18 false (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                               (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q106) 0 (@Tropic.checked q4 q20 _ 15 rfl rfl) q109 :)
                                          have q112 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) (Tropic.Step.cmp_link _ q33 _ _ q81 q9)
                                          have q113 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 7 q18 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 5 q16 15 rfl rfl) (Classical.byContradiction q111) q112 q34
                                          have q114 := Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q97 _ q113)
                                          have q115 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q114) (@Tropic.checked q4 q20 _ 15 rfl rfl)
                                          have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q12) q115
                                          have q117 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) 15 rfl rfl
                                          have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 (Ej 50) 15 rfl rfl) q12 q9 _ q116 q117
                                          have q119 := Tropic.spot_intro q4 q20 2 (Scale.v StageSize.R) 15 rfl rfl
                                          have q121 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q38)
                                          have q124 := fun (q122 : Tropic.Good q4 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q122)
                                          have q132 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q20 _ q72 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 14 _ 15 rfl rfl) _ _ q119 _ _
                                            (Tropic.spot_intro q4 q20 13 2 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                          have q133 := Tropic.spot_intro q4 q20 14 (Tropic.Op.sub q4 2 (Scale.v StageSize.R)) 15 rfl rfl
                                          have q134 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v StageSize.R))) (Tropic.Op.leSub q4 2 (Scale.v StageSize.R)) (Scale.two_le (QS 300000000))
                                          have q137 := fun (q131 : ¬Tropic.Promo q4 true q8 (Scale.v StageSize.R)) => have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q119 q131) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q133 q134) :);
                                            (Tropic.Lin.finish q4 q20 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 15 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14))
                                               (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q135) 1 (@Tropic.checked q4 q20 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                          have q138 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q137)
                                          have q139 := Tropic.Mag.weak _ _ _ _ _ _ q119 _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q33 _ _ q138 q9)
                                            (@Tropic.Mag.rightMark q4 _ _ q5 q22)
                                          have q145 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 16 _ 15 rfl rfl) q19 _
                                            (Tropic.spot_intro q4 q20 10 q19 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q20 12 q11 15 rfl rfl) (@Tropic.Op.subRow q4 q11 q19)))
                                          have q149 := fun (q144 : ¬Tropic.Promo q4 true q19 q11) => have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 12 q11 15 rfl rfl) q144 :); have q147 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q146 (Tropic.Pack.spot (Nat.pow 15 16)) q53 :);
                                            (Tropic.Lin.finish q4 q20 true q19 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q4 q20 10 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 12))) (Tropic.Pack.spot (Nat.pow 15 16)))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q147) 0 (@Tropic.checked q4 q20 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q19) (@And.left _ _
                                            (@Q_large _))) :)
                                          have q150 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149)
                                          have q151 := Tropic.Step.cmp_link _ q33 _ _ q150 (Tropic.Step.cmp_z _ _ _ _ q59)
                                          have q152 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q4 q20 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 11 _ 15 rfl rfl) (Tropic.Step.cost_lb q4 q11) q151 q34
                                          have q153 := Tropic.Mag.plus _ _ _ _ q152 _ (@Tropic.Mag.weak q4 q20 _ q33 q19 _ (Tropic.spot_intro q4 q20 10 q19 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q20 12 q11 15 rfl rfl) q150
                                            (Tropic.Step.cmp_z _ _ _ _ q59) q34)
                                          have q154 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q20 _ _ (@Tropic.Mag.ofUnit q4 q20 _ _ q38) _ (@Tropic.Mag.marked q4 q20 _ q11 _ (@Tropic.spot_intro q4 q20 11 _ 15 rfl rfl)
                                            (@Tropic.Mag.leftMark q4 _ q11 q16 (Tropic.Mag.leftMark _ _ _ _ q22)))) _ q153
                                          have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 10 q19 15 rfl rfl) q59 q9 _ q154 (@Tropic.checked q4 q20 _ 15 rfl rfl)
                                          have q157 := fun (q1 : ¬Scale.Mod Ceiling t) => have q129 := (fun (q120 : Tropic.Cmp q4 q33 q13 q8) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q13 15 rfl rfl) _ _
                                            (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) q120 q124 (Tropic.Mag.twoMark q4 q16) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q13 15 rfl rfl) _
                                            (Tropic.Mag.plus _ _ _ _ q121 _ q125) (@Tropic.checked q4 q20 _ 15 rfl rfl) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 9 t 15 rfl rfl) _ _
                                            (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) size (Tropic.Step.cmp_z q4 q16 t q8 q1) q126 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) _ _
                                            (Tropic.spot_intro q4 q20 9 t 15 rfl rfl) q1 q9 _ q127 (@Tropic.checked q4 q20 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :) :); have q130 := (Tropic.Mag.weak _ _ _ q33 _ _
                                            (Tropic.spot_intro q4 q20 0 q13 15 rfl rfl) _ _ q119 (Tropic.Step.cost_ub _ _ q129) q124 q34 :); have q140 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q20 _ _
                                            (Tropic.Mag.negUnit _ _ _ q38)) _ (Tropic.Mag.plus _ _ _ _ q130 _ q139) :); have q141 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q13 15 rfl rfl) _ q140
                                            (@Tropic.checked q4 q20 _ 15 rfl rfl) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 9 t 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) size
                                            (Tropic.Step.cmp_z q4 q16 t q8 q1) q141 :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q20 9 t 15 rfl rfl) q1 q9 _ q142
                                            (@Tropic.checked q4 q20 _ 15 rfl rfl) :); have q156 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q118 q143) q155 :); (Tropic.Mag.finish _ _ q156 :)
                                          exact Classical.byContradiction q157))).le

end Advert

end OAI.NumberTheory.EllipticRank.Casting
