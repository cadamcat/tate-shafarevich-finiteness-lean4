-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: based on seed Archive.Record, new layout. -/
module
public import OAI.NumberTheory.RankCircuits.Grid.Index
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import OAI.NumberTheory.RankCircuits.Archive.Field
public import OAI.NumberTheory.RankCircuits.Archive.Bands
public import OAI.NumberTheory.RankCircuits.Archive.Pack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square


/-- Fixed archive foundations. -/
structure Filing where
  E : EC.Env
  effective : PNT.Effective
  Spect : Obj.{0}
  [indices : HIdx Spect]
  [nonempty : Nonempty Spect]
  even : Even (hcard Spect)
  spect_mod : gS.Mod (hlog (hcard Spect))
  staff : Staff E
  K0 : ℝˢ
  bound_K0 : 1 ≤ K0 ∧ K0 ≼ 1

namespace Filing
attribute [instance] indices nonempty

variable (z : Filing)

abbrev k := field z.E
abbrev job := Igneous.job z.E
abbrev ambient : Ambient where
  k := z.k
  kit := z.staff.kit
  complex := by
    have h := field_complex z.E
    (suffices q0 : ∀ (capture : EC.Job z.E), (NumberField.IsTotallyComplex (Job.nf capture).K) → @NumberField.IsTotallyComplex ((Job.nf capture).K) ((Job.nf capture).field) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → EC.Job z.E) (q3 : Rep q1 (Igneous.job z.E) q2) => have q12 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), NumberField.IsTotallyComplex
          (Job.nf (q2 (q4.run i))).K) => have q6 := (Transfer.Prog.models_push _ (fun ρ => EC.Job z.E) (fixed (EC.Job z.E)) _ (Igneous.job z.E) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (field._proof_1 z.E) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (k z) _ (fun i => Job.nf (q2 (q4.run i)))
          (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => NumberField.IsTotallyComplex ρ.2.K) _ _ q8 :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _
          (q5 q10)) :); (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
          (@Transfer.Prog.models_empty q1) q3)) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job z.E)) q14 :)
        exact Transfer.doneClose _ _ q16); clear h; intro capture h); exact h
  K0 := z.K0
  bound_K0 := z.bound_K0

theorem kit_mod :
    (QS 200).Mod (z.k.kitCost z.staff.kit) := z.staff.kit_mod

-- For this one, explicit `trop [z.rd_mod]` when needed, as
-- `z.k` depends only on `z.E`.
theorem rd_mod : (QS 200).Mod z.k.rd := z.staff.rd_mod

abbrev paramsAt (s : Camp) (L : Obj.{0}) [HFinite L] [Nonempty L] : Params where
  toAmbient := z.ambient
  toSettings := s.settings z.E L
  fits := {
    log_dg := show s.u.Mod (hlog z.k.dg) from by cases s; (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.le_of_ble_eq_true (Nat.succ 200) 200000000 rfl
                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                           let q5 := Q 200
                                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 200000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                           have q7 := Tropic.Step.cmp_link q4 (Scale.v (Camp.u Camp.main)) (Q 200000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                           have q8 := Tropic.spot_intro q4 (({ base := 39, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 200000000) fun h => hlog (NF.dg
                                                                                                 (k z)))) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => J ^ 8) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 0
                                                             (Tropic.Step.one q4) 39 rfl rfl
                                                           have q9 := Tropic.spot_intro q4 (({ base := 39, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 200000000) fun h => hlog (NF.dg
                                                                                                 (k z)))) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => J ^ 8) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 1
                                                             (Q 200000000) 39 rfl rfl
                                                           have q10 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
                                                           have q11 := Tropic.checked q4 (({ base := 39, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 200000000) fun h => hlog (NF.dg
                                                                                               (k z)))) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => J ^ 8) fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :)
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) 39 rfl rfl
                                                           have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q6 q7 _ q10 q11
                                                           have q15 := fun (q13 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                                             (Tropic.Step.of_zero q4 q5 true q13)
                                                           have q16 := Tropic.spot_intro q4 (({ base := 39, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 200000000) fun h => hlog
                                                                                                  (NF.dg (k z)))) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => J ^ 8) fun h =>
                                                             Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 3 q5 39 rfl rfl
                                                           have q17 := Tropic.spot_intro q4 (({ base := 39, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 200000000) fun h => hlog
                                                                                                  (NF.dg (k z)))) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => J ^ 8) fun h =>
                                                             Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 4 (J ^ 8 :) 39 rfl rfl
                                                           have q18 := Tropic.Mag.ofPow _ _ _ _ q16 _ _ q17 _ (@Eq.refl (Obj.El (fixed ℝ)) (J ^ 8 :)) q15
                                                           have q19 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q5 (Scale.v (Camp.u Camp.main))) _ q18
                                                           have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q8)) _ q19
                                                           have q21 := Tropic.spot_intro q4 (({ base := 39, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Q 200000000) fun h => hlog
                                                                                                  (NF.dg (k z)))) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h => J ^ 8) fun h =>
                                                             Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 5 (Tropic.Step.cost q4 q5) 39 rfl rfl
                                                           have q22 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v (Camp.u Camp.main)))
                                                           have q23 := Tropic.Mag.marked _ _ _ _ _ q21 (Tropic.Mag.leftMark _ _ _ _ q22)
                                                           have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q23 8) _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ q5 _ q16 _ _ q21 (@Tropic.Step.cost_lb q4 q5) q15
                                                             (@Tropic.Mag.twoMark q4 _)) 8)
                                                           have q28 := fun (q1 : ¬Scale.Mod (Camp.u Camp.main) (hlog (NF.dg (k z)))) => have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _
                                                             (@Tropic.spot_intro q4 _ 2 _ 39 rfl rfl) _ _ q17 (@And.right _ _ (@field_deg _)) (@Tropic.Step.cmp_z q4 _ _ _ q1) (@Tropic.Mag.twoMark q4 _)) _ q24 :);
                                                             have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 2 _ 39 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q20 _ q25) (@Tropic.checked q4 _ _ 39 rfl rfl) :);
                                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q26) :)
                                                           exact Classical.byContradiction q28)
    rd := show s.u.Mod z.k.rd from by cases s; (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.le_of_ble_eq_true (Nat.succ 200) 200000000 rfl
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                let q5 := Tropic.Step.one q4
                                                have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 200) (Q 200000000) q5) (@Iff.refl _) (Q_gap q2)
                                                let q7 := Scale.v (Camp.u Camp.main)
                                                have q8 := Tropic.Step.cmp_link q4 q7 (Q 200000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                let q9 := Tropic.Step.cost q4 (Scale.v (QS 200))
                                                have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (QS 200))) (Tropic.fork q4 4
                                                  (Tropic.fork q4 3 (fun h => Q 200000000) fun h => NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 1 q5 11 rfl rfl
                                                have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (QS 200))) (Tropic.fork q4 4
                                                  (Tropic.fork q4 3 (fun h => Q 200000000) fun h => NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 3 (Q 200000000) 11 rfl rfl
                                                have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Q 200) q7)
                                                have q14 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11 (And.right (QS_cmp 200000000)) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rightMark _ _ _ _ q13)
                                                have q15 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (QS 200))) (Tropic.fork q4 4
                                                  (Tropic.fork q4 3 (fun h => Q 200000000) fun h => NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11 3))))) 11 rfl rfl
                                                have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q12 q6 q8 _ q14 q15
                                                let q18 := Tropic.Step.two q4
                                                have q21 := fun (q19 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q19)
                                                have q28 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (QS 200))) (Tropic.fork q4 4
                                                  (Tropic.fork q4 3 (fun h => Q 200000000) fun h => NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 0 q9 11 rfl rfl
                                                have q29 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (QS 200))) (Tropic.fork q4 4
                                                  (Tropic.fork q4 3 (fun h => Q 200000000) fun h => NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 2 (Scale.v (QS 200)) 11 rfl rfl
                                                have q30 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Q 200) q7)
                                                have q33 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q5 _ q11 1 2 (@Tropic.Op.castRow q4 2)) _
                                                  (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) _ _ q29 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                have q34 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (QS 200))) (Tropic.fork q4 4
                                                  (Tropic.fork q4 3 (fun h => Q 200000000) fun h => NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 6 (Tropic.Op.sub q4 2 (Scale.v
                                                  (QS 200))) 11 rfl rfl
                                                have q35 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (QS 200)))) (Tropic.Op.leSub q4 2 (Scale.v (QS 200))) (Scale.two_le (QS 200))
                                                have q38 := fun (q32 : ¬Tropic.Promo q4 true q5 (Scale.v (QS 200))) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q34 q35) :);
                                                  (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (QS 200))) (Tropic.fork q4 4 (Tropic.fork q4 3
                                                     (fun h => Q 200000000) fun h => NF.rd (k z)) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q11
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 1 (@Tropic.checked q4 _ _ 11 rfl rfl)
                                                     (Tropic.Step.pos_one q4) :)
                                                have q39 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38)
                                                have q40 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q11 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q18 _ _ q39 q8) (@Tropic.Mag.leftMark q4 _ _ q7 q13)
                                                have q46 := fun (q1 : ¬Scale.Mod (Camp.u Camp.main) (NF.rd (k z))) => have q27 := (fun (q17 : Tropic.Cmp q4 q18 q9 q5) => have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ _ q11 q17 q21 (Tropic.Mag.twoMark q4 q7) :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q7 _ (@Tropic.Mag.negUnit q4 _ _
                                                  (@Tropic.Mag.ofOne q4 _ _ q11))) _ q22 :); have q24 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ q23 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                  have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q11 (rd_mod z) (Tropic.Step.cmp_z q4 q7 (NF.rd (k z)) q5 q1) q24 :);
                                                  have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q8 _ q25 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :);
                                                  have q31 := (Tropic.Mag.weak _ _ _ q18 _ _ q28 _ _ q29 (Tropic.Step.cost_ub _ _ q27) q21 q30 :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _
                                                  (@Tropic.Mag.ofOne q4 _ _ q11))) _ (Tropic.Mag.plus _ _ _ _ q31 _ q40) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q9 11 rfl rfl) _ q41
                                                  (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q11 (rd_mod z) (Tropic.Step.cmp_z q4 q7 (NF.rd
                                                  (k z)) q5 q1) q42 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q8 _ q43 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q44) :)
                                                exact Classical.byContradiction q46)
    kit := show s.u.Mod (z.k.kitCost z.staff.kit) from by cases s; (set_option backward.isDefEq.respectTransparency false in
                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                    let q5 := Q 200
                                                                    have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                      (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                    let q8 := Tropic.Step.one q4
                                                                    have q9 := Tropic.Step.cmp_link q4 (Scale.v (QS 200)) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                                                    let q10 := Tropic.Step.cost q4 (Scale.v (QS 200))
                                                                    have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 (Q 200000000)) fun h => q8)
                                                                                                          (Tropic.fork q4 2 (fun h => Q 200000000) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (QS 200)) fun h =>
                                                                      NF.kitCost (k z) z.staff.kit) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 1 q8 11 rfl rfl
                                                                    have q13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q12)
                                                                    have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q5 (Scale.v (Camp.u Camp.main))) _ q13
                                                                    let q16 := Tropic.Step.two q4
                                                                    have q17 := @Nat.le_of_ble_eq_true (Nat.succ 200) 200000000 rfl
                                                                    have q18 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 200000000) q8) (@Iff.refl _) (Q_gap q17)
                                                                    have q19 := Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.cost_lb q4 (Q 200000000)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                                    have q23 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 (Q 200000000)) fun h => q8)
                                                                                                          (Tropic.fork q4 2 (fun h => Q 200000000) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (QS 200)) fun h =>
                                                                      NF.kitCost (k z) z.staff.kit) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 0 (Tropic.Step.cost q4 (Q 200000000)) 11 rfl rfl
                                                                    have q26 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 (Q 200000000)) fun h => q8)
                                                                                                          (Tropic.fork q4 2 (fun h => Q 200000000) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (QS 200)) fun h =>
                                                                      NF.kitCost (k z) z.staff.kit) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 2 (Q 200000000) 11 rfl rfl
                                                                    have q27 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 (Q 200000000)) fun h => q8)
                                                                                                       (Tropic.fork q4 2 (fun h => Q 200000000) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (QS 200)) fun h =>
                                                                      NF.kitCost (k z) z.staff.kit) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                                                                    have q29 := fun (q15 : Tropic.Cmp q4 q16 (Tropic.Step.cost q4 (Q 200000000)) q8) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                      (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ _ q12 q15 q19 (Tropic.Mag.twoMark q4 q5) :); have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q5 _ q13) _ q20 :);
                                                                      have q22 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q21 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q24 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.marked _ _ _ _ _ q23 q22) _ (@Tropic.Mag.weak q4 _ q5 q16 _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ q23 (Tropic.Step.cost_lb q4 (Q 200000000))
                                                                      (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q4 q5)) :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q5 _ (Tropic.Mag.ofOne _ _ _ q12)) _ q24 :);
                                                                      have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q26 q18 q9 _ q25 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                                    have q30 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v (Camp.u Camp.main)))
                                                                    have q31 := Tropic.Mag.weak _ _ _ q16 _ _ q23 _ _ q26 (Tropic.Step.cost_ub _ _ q29) q19 q30
                                                                    have q32 := Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q26 q8 _ q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                                      (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _)))
                                                                    have q33 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q14 _ q32) (@Tropic.checked q4 _ _ 11 rfl rfl)
                                                                    have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q23 q33) _ (@Tropic.Mag.weak q4 _ _ q16 _ _ q26 _ _ q23 (Tropic.Step.cost_lb q4 (Q 200000000))
                                                                      (Tropic.Step.cmp_z _ _ _ _ q18) q30)
                                                                    have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q8 11 rfl rfl))) _ q34
                                                                    have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q26 q18 q9 _ q35 q27
                                                                    have q41 := fun (q39 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q39)
                                                                    have q42 := Tropic.Mag.twoMark q4 (Scale.v (Camp.u Camp.main))
                                                                    have q49 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 (Q 200000000)) fun h => q8)
                                                                                                          (Tropic.fork q4 2 (fun h => Q 200000000) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (QS 200)) fun h =>
                                                                      NF.kitCost (k z) z.staff.kit) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 3 q10 11 rfl rfl
                                                                    have q50 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 (Q 200000000)) fun h => q8)
                                                                                                          (Tropic.fork q4 2 (fun h => Q 200000000) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (QS 200)) fun h =>
                                                                      NF.kitCost (k z) z.staff.kit) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 4 (Scale.v (QS 200)) 11 rfl rfl
                                                                    have q53 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) q8 _ q12 1 2
                                                                      (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 11 rfl rfl) _ _ q50 _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl)
                                                                      (@Tropic.Op.subRow q4 _ _)))
                                                                    have q54 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 (Q 200000000)) fun h => q8)
                                                                                                          (Tropic.fork q4 2 (fun h => Q 200000000) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (QS 200)) fun h =>
                                                                      NF.kitCost (k z) z.staff.kit) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) 7 (Tropic.Op.sub q4 2 (Scale.v (QS 200))) 11 rfl rfl
                                                                    have q55 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (QS 200)))) (Tropic.Op.leSub q4 2 (Scale.v (QS 200))) (Scale.two_le (QS 200))
                                                                    have q58 := fun (q52 : ¬Tropic.Promo q4 true q8 (Scale.v (QS 200))) => have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q50 q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q54 q55) :);
                                                                      (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 (Q 200000000)) fun h => q8)
                                                                                                 (Tropic.fork q4 2 (fun h => Q 200000000) fun h => q10)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Scale.v (QS 200)) fun h => NF.kitCost
                                                                         (k z) z.staff.kit) (Tropic.fork q4 6 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (QS 200)))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q12
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                                                                         (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                    have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
                                                                    have q60 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v (Camp.u Camp.main)))
                                                                    have q61 := Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ q12 (And.left (QS_cmp 200)) (Tropic.Step.cmp_link _ q16 _ _ q59 q9) (Tropic.Mag.leftMark _ _ _ _ q60)
                                                                    have q67 := fun (q1 : ¬Scale.Mod (Camp.u Camp.main) (NF.kitCost (k z) z.staff.kit)) => have q37 := (Tropic.Step.cmp_z q4 (Scale.v (Camp.u Camp.main)) (NF.kitCost
                                                                      (k z) z.staff.kit) q8 q1 :); have q48 := (fun (q38 : Tropic.Cmp q4 q16 q10 q8) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                      (@Tropic.spot_intro q4 _ 3 q10 11 rfl rfl) _ _ q12 q38 q41 q42 :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ q13) _ q43 :);
                                                                      have q45 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q10 11 rfl rfl) _ q44 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                                      have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q12 (kit_mod z) q37 q45 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                                                                      (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q1 q9 _ q46 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
                                                                      have q51 := (Tropic.Mag.weak _ _ _ q16 _ _ q49 _ _ q50 (Tropic.Step.cost_ub _ _ q48) q41 q30 :); have q62 := (Tropic.Mag.plus _ _ _ _ q14 _
                                                                      (Tropic.Mag.plus _ _ _ _ q51 _ q61) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q10 11 rfl rfl) _ q62
                                                                      (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q12 (kit_mod z) q37 q63 :);
                                                                      have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q1 q9 _ q64 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q65) :)
                                                                    exact Classical.byContradiction q67)
    ram := fun p h => s.bad_mem z.E p (z.staff.ram _ h)
  }

set_option synthInstance.maxSize 4096

/-- Lane layout of the final archive. -/
abbrev lanes := z.Spect ×ᵢ (Active z.E ×ᵢ Pack z.E)

abbrev params := z.paramsAt .main z.lanes


theorem spect_card :
    1 ≤ (hcard z.Spect : ℝˢ) ∧ (hcard z.Spect : ℝˢ) ≤ Cloud 680000000 :=
  Ramp.card_limits_step _ _ (by unfold Ramp.info; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := hlog (hnatCast (hcard z.Spect))
                                                   let q3 := Slack 680000000
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Q 509999999
                                                   let q7 := Tropic.Step.one q5
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q3 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                   let q10 := Q 1000000
                                                   let q11 := Tropic.Step.zero q5
                                                   have q13 := fun (q9 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q11 q10) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q5 q10 true q9)
                                                   have q14 := Tropic.Step.cmp_link q5 (Scale.v gS) q10 q7 (@And.right _ _ (@QS_cmp _)) q13
                                                   let q16 := Tropic.Step.cost q5 (Scale.v gS)
                                                   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q18 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q16) fun h => q7) (Tropic.fork q5 2 (fun h => Scale.v gS)
                                                                                      (Tropic.fork q5 3 (fun h => q3) fun h => q2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q6) fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 7
                                                     (fun h => Tropic.Op.sub q5 q2 q3) (Tropic.fork q5 8 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v gS)))) }
                                                   have q19 := Tropic.spot_intro q5 q18 7 (Tropic.Op.sub q5 q2 q3) 11 rfl rfl
                                                   have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
                                                   have q21 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q20)
                                                   have q33 := fun (q31 : Tropic.Good q5 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q11 q3) (@And.left _ _ (@Slack_growth _))
                                                     (Tropic.Step.of_zero q5 q3 true q31)
                                                   let q34 := Tropic.Step.two q5
                                                   have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl)
                                                   have q36 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q6 q10) _ (Tropic.Mag.negUnit _ _ _ q35)
                                                   have q37 := Tropic.spot_intro q5 q18 2 (Scale.v gS) 11 rfl rfl
                                                   have q39 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q35)
                                                   have q42 := fun (q40 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
                                                   have q49 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q6 q10)
                                                   have q52 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 8 _ 11 rfl rfl) q7 _
                                                     (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 9 _ 11 rfl rfl) _ _ q37 _ _
                                                     (@Tropic.spot_intro q5 q18 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                   have q53 := Tropic.spot_intro q5 q18 9 (Tropic.Op.sub q5 2 (Scale.v gS)) 11 rfl rfl
                                                   have q54 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v gS))) (Tropic.Op.leSub q5 2 (Scale.v gS)) (Scale.two_le (QS 1000000))
                                                   have q57 := fun (q51 : ¬Tropic.Promo q5 true q7 (Scale.v gS)) => have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q53 q54) :);
                                                     (Tropic.Lin.finish q5 q18 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q55) 1 (@Tropic.checked q5 q18 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                   have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                                   have q59 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q34 _ _ q58 q14)
                                                     (@Tropic.Mag.rightMark q5 _ q6 q10 (@Tropic.Mag.rootMark q5 _))
                                                   have q65 := @Nat.le_of_ble_eq_true (Nat.succ 1000000) 509999999 rfl
                                                   have q66 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q6 q7) (@Iff.refl _) (Q_gap q65)
                                                   have q67 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q5 q18 5 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 6 _ 11 rfl rfl) (Tropic.Step.cost_lb q5 q6)
                                                     (Tropic.Step.cmp_z _ _ _ _ q66) q49
                                                   have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q18 _ q6 _ (@Tropic.spot_intro q5 q18 6 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ q6 q10 (@Tropic.Mag.rootMark q5 _))) _ q67
                                                   have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ q35) _ q68
                                                   have q70 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                                                   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q6 11 rfl rfl) q66 q14 _ q69 q70
                                                   have q73 := fun (q1 : ¬q2 ≤ q3) => have q25 := (fun (q23 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q3)
                                                     (@Tropic.Step.sign_cover q5 _ q23)) :); have q26 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 (Classical.byContradiction q25) :); have q29 := (fun (q15 : ¬Tropic.Promo q5 true q3 q2) =>
                                                     have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q2 11 rfl rfl) q15 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 11 4))) q22 (Tropic.Pack.spot (Nat.pow 11 7)) q26 :); (Tropic.Lin.finish q5 q18 true q3 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q3 11 rfl rfl)
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q27) 0
                                                     (@Tropic.checked q5 q18 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q11 q3) (@And.left _ _ (@Slack_growth _))) :) :); have q30 := (Tropic.Step.promo_cmp _ _ _ _
                                                     (Classical.byContradiction q29) :); have q46 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q5 q18 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q2 11 rfl rfl) q30 q33
                                                     (Tropic.Mag.twoMark q5 q6) :); have q48 := (fun (q38 : Tropic.Cmp q5 q34 q16 q7) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q16 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) q38 q42 (Tropic.Mag.twoMark q5 q6) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q16 11 rfl rfl) _
                                                     (Tropic.Mag.plus _ _ _ _ q39 _ q43) (@Tropic.checked q5 q18 _ 11 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q2 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) (spect_mod z) (Tropic.Step.cmp_link _ q34 _ _ q30 q33) q44 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q3 11 rfl rfl) q8 q14 _ (Tropic.Mag.plus _ _ _ _ q45 _ q46) (@Tropic.checked q5 q18 _ 11 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ q47 :) :); have q50 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q5 q18 0 q16 11 rfl rfl) _ _ q37 (Tropic.Step.cost_ub _ _ q48) q42 q49 :);
                                                     have q60 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q50 _ q59) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q16 11 rfl rfl) _ q60
                                                     (@Tropic.checked q5 q18 _ 11 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q7 11 rfl rfl) (spect_mod z)
                                                     (Tropic.Step.cmp_link _ q34 _ _ q30 q33) q61 :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.weak q5 q18 _ q34 q3 _ (Tropic.spot_intro q5 q18 3 q3 11 rfl rfl) q2 _
                                                     (Tropic.spot_intro q5 q18 4 q2 11 rfl rfl) q30 q33 q49) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ _ 3 q3 11 rfl rfl) q8 q14 _ q63 (@Tropic.checked q5 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q71) :)
                                                   exact Classical.byContradiction q73))

instance : Testable z.Spect := by
  rw [testable_iff_card]; (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast (hcard z.Spect)
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                           have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                                Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7
                             (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) 2 (Tropic.Step.cost q5 (Cloud 680000000)) 9 rfl rfl
                           have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH (Cloud 680000000)) (Cloud 1))
                           have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                           have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q9 q11)
                           have q13 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) (Cloud 680000000) q6) (@Iff.refl _) (spire_cloud 680000000)
                           let q14 := Tropic.Step.two q5
                           have q15 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                                 Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7
                             (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) 3 (Cloud 680000000) 9 rfl rfl
                           have q16 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH (Cloud 680000000)) (Cloud 1))
                           have q17 := Tropic.Mag.weak _ _ _ q14 _ _ q15 _ _ q9 (Tropic.Step.cost_lb q5 (Cloud 680000000)) (Tropic.Step.cmp_z _ _ _ _ q13) q16
                           have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                                 Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7
                             (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) 8 (Tropic.Op.sub q5 q2 (Cloud 680000000)) 9 rfl rfl
                           have q20 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Cloud 680000000))) (Tropic.Op.leSub q5 q2 (Cloud 680000000)) (@And.right _ _ (@spect_card z))
                           have q30 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                                 Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7
                             (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) 0 q6 9 rfl rfl
                           have q31 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                                 Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7
                             (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) 1 q2 9 rfl rfl
                           have q32 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                              Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                           have q34 := @Nat.le_of_ble_eq_true (Nat.succ 1) 680000000 rfl
                           have q35 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 680000000) (Cloud 1) q6) (@Iff.refl _) (Cloud_gap q34)
                           have q36 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                                 Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7
                             (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) 4 (Cloud 1) 9 rfl rfl
                           have q37 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                                 Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7
                             (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) 5 (Tropic.Step.cost q5 (Cloud 1)) 9 rfl rfl
                           have q38 := Tropic.Mag.weak _ _ _ q14 _ _ q36 _ _ q37 (Tropic.Step.cost_lb q5 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q35) q16
                           have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q10)) _ q38
                           have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ q39
                           have q41 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                              Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 9 4))))))) 9 rfl rfl
                           have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q36 q35 q8 _ q40 q41
                           have q43 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 1) horizonH q6) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                           have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl)
                             (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))) _ (@Tropic.Mag.weak q5 _ _ q14 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl)
                             (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q6 q43) q16))
                           have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q43 q8 _ q44 (@Tropic.checked q5 _ _ 9 rfl rfl)
                           have q47 := fun (q1 : ¬Grow horizonH q2 1) => have q25 := (fun (q23 : Tropic.Good q5 true true q2) => have q24 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard z.Spect)) q23 :);
                             (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q24 :) :); have q27 := (fun (q18 : ¬Tropic.Cmp q5 q14 q2 (Cloud 680000000)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q20) :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 9 rfl rfl) _ _ q15 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q21 :);
                             (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Cloud 680000000)) fun h =>
                                                        Cloud 680000000)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h =>
                             Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 (Cloud 680000000)))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q22 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q25 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q15
                             (Classical.byContradiction q27) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) q16 :); have q29 := (Tropic.Mag.plus _ _ _ _ q12 _ (Tropic.Mag.plus _ _ _ _ q17 _ q28) :);
                             have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q8 _ q29 q32 :); have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q42) q45 :); (Tropic.Mag.finish _ _ q46 :)
                           exact Classical.byContradiction q47)

example : Testable z.lanes := inferInstance

theorem lanes_card : (hcard z.lanes : ℝˢ) ≤ Cloud 640000000 := by
  rw [lanes,card_prod,card_prod]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard z.Spect)
   let q3 : (Hy ℝ) := hnatCast (hcard (Active z.E))
   let q4 : (Hy ℝ) := hnatCast (hcard (Pack z.E))
   let q5 := q3 * q4
   let q6 := q2 * q5
   let q7 := Cloud 640000000
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   have q12 := fun (q8 : Tropic.Good q10 false false (Tropic.Step.one q10)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q15 := Tropic.Step.two q10
   let q16 := Cloud 680000000
   let q17 : (Tropic.Basis q10) := { base := 27, env := Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Tropic.Step.one q10) (Tropic.fork q10 1 (fun h => q7) fun h => q3)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h =>
                                       q4) fun h => q5) (Tropic.fork q10 5 (fun h => q2) fun h => q6))) (Tropic.fork q10 10 (Tropic.fork q10 8 (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 (Cloud 649999988)) fun h => Cloud 649999988)
     (Tropic.fork q10 9 (fun h => Tropic.Step.cost q10 q16) fun h => q16)) (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => Tropic.Op.sub q10 q6 q7) fun h => Tropic.Op.sub q10 q2 q16) (Tropic.fork q10 13 (fun h => Tropic.Op.sub q10 q3 q16)
     fun h => Tropic.Op.sub q10 q4 (Cloud 649999988)))) }
   have q18 := Tropic.spot_intro q10 q17 11 (Tropic.Op.sub q10 q6 q7) 27 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q10 q17 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro q10 q17 6 q6 27 rfl rfl) (Tropic.Op.subRow q10 q6 q7)
   have q20 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q29 := @Nat.le_of_ble_eq_true (Nat.succ 640000000) 649999988 rfl
   have q30 := @Iff.mp _ (¬Tropic.Cmp q10 (Cloud 649999988) q7 (Tropic.Step.one q10)) (@Iff.refl _) (Cloud_gap q29)
   have q36 := Tropic.spot_intro q10 q17 8 (Cloud 649999988) 27 rfl rfl
   have q37 := @Nat.le_of_ble_eq_true (Nat.succ 649999988) 680000000 rfl
   have q38 := @Iff.mp _ (¬Tropic.Cmp q10 q16 (Cloud 649999988) (Tropic.Step.one q10)) (@Iff.refl _) (Cloud_gap q37)
   have q39 := Tropic.spot_intro q10 q17 7 (Tropic.Step.cost q10 (Cloud 649999988)) 27 rfl rfl
   have q40 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Cloud 649999988) q16)
   have q41 := Tropic.Mag.weak _ _ _ q15 _ _ q36 _ _ q39 (Tropic.Step.cost_lb q10 (Cloud 649999988)) (Tropic.Step.cmp_z _ _ _ _ q38) q40
   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q17 _ _ _ (@Tropic.spot_intro q10 q17 7 _ 27 rfl rfl) (@Tropic.Mag.leftMark q10 _ _ q16 (@Tropic.Mag.rootMark q10 _))) _ q41
   have q44 := Tropic.spot_intro q10 q17 9 (Tropic.Step.cost q10 q16) 27 rfl rfl
   have q45 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Cloud 649999988) q16)
   have q46 := Tropic.Mag.marked _ _ _ _ _ q44 (Tropic.Mag.rightMark _ _ _ _ q45)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q10 (expJ 1000000) q16 (Tropic.Step.one q10)) (@Iff.refl _) (spire_cloud 680000000)
   have q48 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q10 q17 10 q16 27 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q10 q16) (Tropic.Step.cmp_z _ _ _ _ q47) q40
   have q53 := Tropic.spot_intro q10 q17 12 (Tropic.Op.sub q10 q2 q16) 27 rfl rfl
   have q54 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q2 q16)) (Tropic.Op.leSub q10 q2 q16) (@And.right _ _ (@spect_card z))
   have q69 := Tropic.spot_intro q10 q17 13 (Tropic.Op.sub q10 q3 q16) 27 rfl rfl
   have q70 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q3 q16)) (Tropic.Op.leSub q10 q3 q16) (@And.right _ _ (@active_card _))
   have q86 := Tropic.spot_intro q10 q17 14 (Tropic.Op.sub q10 q4 (Cloud 649999988)) 27 rfl rfl
   have q87 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q4 (Cloud 649999988))) (Tropic.Op.leSub q10 q4 (Cloud 649999988)) (@And.right _ _ (@pack_card _))
   have q91 := fun (q85 : ¬Tropic.Cmp q10 q15 q4 (Cloud 649999988)) => have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q36 q85) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q86 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q17 _ q4 _ (@Tropic.Lin.radd q10 q17 _ _
     (@Tropic.spot_intro q10 q17 14 _ 27 rfl rfl) _ _ q36 q4 _ (Tropic.spot_intro q10 q17 3 q4 27 rfl rfl) (@Tropic.Op.subRow q10 q4 _))) _ q88 :);
     (Tropic.Lin.finish q10 q17 true q4 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q10 q17 3 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot
        (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) q89 0
        (@Tropic.checked q10 q17 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q4) (@And.left _ _ (@pack_card _))) :)
   have q94 := fun (q92 : Tropic.Good q10 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q10 true true q4) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q4) (@And.left _ _ (@pack_card _)) (Tropic.Step.of_zero q10 q4 true q92)
   have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q17 3 q4 27 rfl rfl) _ _ q36 (Classical.byContradiction q91) q94 q40
   have q98 := Tropic.spot_intro q10 q17 0 (Tropic.Step.one q10) 27 rfl rfl
   have q99 := Tropic.checked q10 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) 2) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))))) 27 rfl rfl
   have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ q98 _ _ q36 q38 q12 _ (@Tropic.Mag.plus q10 q17 _ _ (@Tropic.Mag.ofUnit q10 q17 _ _ (@Tropic.Mag.ofOne q10 q17 _ q98)) _ q42) (@Tropic.checked q10 q17 _ 27 rfl rfl)
   have q103 := fun (q1 : ¬q6 ≤ q7) => have q24 := (fun (q22 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q6 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q6 q7) (@Tropic.Step.sign_cover q10 _ q22)) :);
     have q25 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 (Classical.byContradiction q24) :); have q28 := (fun (q14 : ¬Tropic.Cmp q10 q15 q7 q6) => have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q17 6 q6 27 rfl rfl) q14 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q21 (Tropic.Pack.spot (Nat.pow 27 11)) q25 :); (Tropic.Lin.finish q10 q17 true q7 true
     (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro q10 _ 1 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q26) 0
     (@Tropic.checked q10 q17 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q7) (@And.left _ _ (@Cloud_growth _))) :) :); have q32 := (fun (q13 : Tropic.Good q10 false false q5) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Step.prod_right q10 q2 q5 q6 rfl q13) :); have q33 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q17 2 q3 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q17 3 q4 27 rfl rfl) _ _ (Tropic.spot_intro q10 q17 4 q5 27 rfl rfl) (@Eq.refl (Hy ℝ) q5) q32 :); have q34 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Cloud 649999988) q16) _ q33 :);
     have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 0 _ 27 rfl rfl))) _ q34 :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q17 _ _
     (@Tropic.Mag.ofMul q10 q17 q2 _ (@Tropic.spot_intro q10 q17 5 q2 27 rfl rfl) q5 _ (Tropic.spot_intro q10 q17 4 q5 27 rfl rfl) q6 _ (Tropic.spot_intro q10 q17 6 q6 27 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q15 q7 q6
     (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30)))) _ q42 :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q48 2) _ (@Tropic.Mag.weak q10 q17 _ q15 q7 _ (Tropic.spot_intro q10 q17 1 q7 27 rfl rfl) q6 _
     (Tropic.spot_intro q10 q17 6 q6 27 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) q40) :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q46 2) _ q49 :); have q60 := (fun
     (q57 : Tropic.Good q10 true true q2) => have q58 := (Tropic.Step.sign_zero q10 q2 (trop_hnatCast (hcard z.Spect)) q57 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30)
     (Tropic.Step.prod_left q10 q2 q5 q6 rfl q58) :) :); have q62 := (fun (q51 : ¬Tropic.Cmp q10 q15 q2 q16) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q17 10 q16 27 rfl rfl) q51 :);
     have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q53 q54) :); have q56 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q10 q17 _ q2 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 12 _ 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q17 10 q16 27 rfl rfl) q2 _ (Tropic.spot_intro q10 q17 5 q2 27 rfl rfl)
     (@Tropic.Op.subRow q10 q2 q16))) _ q55 :); (Tropic.Lin.finish q10 q17 true q2 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q10 q17 5 q2 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 12))))) q56 0 (@Tropic.checked q10 q17 _ 27 rfl rfl) q60 :) :); have q65 := (fun (q63 : Tropic.Good q10 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30)
     (Tropic.Step.prod_left q10 q2 q5 q6 rfl q63) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q17 5 q2 27 rfl rfl) _ _ (Tropic.spot_intro q10 q17 10 q16 27 rfl rfl) (Classical.byContradiction q62) q65 q40 :);
     have q77 := (fun (q73 : Tropic.Good q10 true true q3) => have q74 := (Tropic.Step.sign_zero q10 q3 (trop_hnatCast (hcard (Active z.E))) q73 :); have q75 := (Tropic.Step.prod_right q10 q2 q5 q6 rfl
     (Tropic.Step.prod_left q10 q3 q4 q5 rfl q74) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q30) q75 :) :); have q79 := (fun (q67 : ¬Tropic.Cmp q10 q15 q3 q16) =>
     have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q17 10 q16 27 rfl rfl) q67 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q68 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q69 q70) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q17 _ q3 _ (@Tropic.Lin.radd q10 q17 _ _
     (@Tropic.spot_intro q10 q17 13 _ 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q17 10 q16 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q17 2 q3 27 rfl rfl) (@Tropic.Op.subRow q10 q3 q16))) _ q71 :); (Tropic.Lin.finish q10 q17 true q3 true
     (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q10 q17 2 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) q72 0 (@Tropic.checked q10 q17 _ 27 rfl rfl) q77 :) :);
     have q83 := (fun (q80 : Tropic.Good q10 false false q3) => have q81 := (Tropic.Step.prod_right q10 q2 q5 q6 rfl (Tropic.Step.prod_left q10 q3 q4 q5 rfl q80) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
     (Tropic.Step.cmp_z _ _ _ _ q30) q81 :) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q17 2 q3 27 rfl rfl) _ _ (Tropic.spot_intro q10 q17 10 q16 27 rfl rfl) (Classical.byContradiction q79) q83 q40 :);
     have q96 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q84 _ q95) :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q43) _ (Tropic.Mag.plus _ _ _ _ q50 _ q96) :);
     have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ q98 _ _ (Tropic.spot_intro q10 q17 1 q7 27 rfl rfl) q30 q12 _ q97 q99 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q100 q101) :)
   exact Classical.byContradiction q103)

end Filing
end OAI.NumberTheory.RankCircuits
