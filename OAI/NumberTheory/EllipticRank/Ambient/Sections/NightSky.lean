-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.ThroughSlot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Run
variable (z : Run)

variable [PrismAPI] [z.toPlayhouse.OffBook]

/-- Tight dimension. Lower bound via degenerate radix pair. -/
lemma axis_dim {x} (h : z.Size x) :
    (z.axis x).dim = z.base.unit * z.G.res x := by
  have e : z.cfg.logSize 1 = 0 := by
    (suffices q0 : ∀ (capture : Production), @Eq ℝ (@HDiv.hDiv ℝ ℝ ℝ _ (@Real.log (@Nat.cast ℝ _ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Nat.cast capture.dial.n)) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := z.p
        let q5 := (cfg z).n
        have q6 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog (hnatCast 1)) (hnatCast q5)
        have q24 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 1) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast 1) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast 1) _ (fun i => Nat.cast 1) (@Transfer.Prog.models_empty q1) q8 :);
          have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast 1)) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast 1)) _ (fun i => Real.log (Nat.cast 1))
          (@Transfer.Prog.models_empty q1) q10 :); have q22 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q4 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf q4) _ (fun i =>
          (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf q4)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i =>
          (q2 i).dial.n) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hnatCast q5) _ (fun i => Nat.cast (q2 i).dial.n) q11 q17 :); have q19 := (Transfer.tr_eq _ _ (Params.logSize (cfg z) 1) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q18) (@Transfer.tr_std q1 ℝ 0) :);
          have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q22 :)
        exact Transfer.doneClose _ _ q24); intro capture); simp
  have h' := z.pair_through z.size_zero h (m := 1) (by (suffices q0 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                           have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                                           have q3 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q2 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                                                           have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q3
                                                           exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); norm_num) e.ge (by
    rw [e]; (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1
             let q2 := x + 0
             let q3 := z.toPlayhouse
             let q4 := Playhouse.widthTape q3
             let q5 : (Hy ℝ) := hnatCast (Playhouse.n q3)
             let q6 := 1 / q5
             let q7 := q4 + q6
             have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
             let q10 := Tropic.Step.zero q9
             let q11 := Tropic.Op.inv q9 q5
             let q12 := Tropic.Op.sub q9 q2 q7
             let q13 := Playhouse.bar q3 ^ 2
             let q14 := Tropic.Op.sub q9 x q13
             have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             let q16 := 2 * Playhouse.master q3
             let q17 := Tropic.Op.sub q9 q16 q4
             let q18 : (Tropic.Basis q9) := { base := 27, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x) (Tropic.fork q9 1 (fun h => q10) fun h => q2)) (Tropic.fork q9 3 (fun h => q6) (Tropic.fork q9 4 (fun h =>
                                                q11) fun h => q4))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q7) (Tropic.fork q9 7 (fun h => q12) fun h => q14)) (Tropic.fork q9 9 (fun h => q13) (Tropic.fork q9 10 (fun h => q16)
               fun h => q17))) }
             have q19 := Tropic.Op.scaleMul _ _ _ q6 _ _ (Tropic.Op.divRow q9 (Tropic.Step.one q9) q5) (Tropic.Op.oneRow q9)
             have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 3 q6 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q11 27 rfl rfl) _ _ q19
             have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 5 q4 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q6 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q7 27 rfl rfl) rfl
             have q22 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q21)
             have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 0 x 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q2 27 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
             have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 8 q14 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 9 q13 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 x 27 rfl rfl) (Tropic.Op.subRow q9 x q13)
             have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q12 _ (@Tropic.spot_intro q9 q18 7 q12 27 rfl rfl) q7 _ (Tropic.spot_intro q9 q18 6 q7 27 rfl rfl) q2 _
               (Tropic.spot_intro q9 q18 2 q2 27 rfl rfl) (@Tropic.Op.subRow q9 q2 q7))) _ q24
             have q26 := Tropic.Op.scaleMul q9 2 q13 q16 1 2 rfl (Tropic.Op.castRow q9 2)
             have q27 := Tropic.Lin.rscale q9 q18 q16 (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q9 q18 10 q16 27 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q9 q18 9 q13 27 rfl rfl) 1 2 q26
             have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 11 q17 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 q4 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 10 q16 27 rfl rfl) (Tropic.Op.subRow q9 q16 q4)
             have q29 := Tropic.Lin.rzPlus q9 q18 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2))) q27 (Tropic.Pack.plus (Tropic.Pack.plus
               (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) q28
             have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q22) _ (Tropic.Lin.rzPlus _ _ _ q25 _ q29)
             have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
             have q32 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q18 1 q10 27 rfl rfl) q31
             have q39 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q9 q18 9 q13 27 rfl rfl) (@Tropic.Step.pow_even q9 _ q13 1 rfl)
             have q40 := @Iff.mp (x ≤ Playhouse.master q3) (Tropic.Good q9 true true q14) (Tropic.Op.leSub q9 x q13) (And.right h)
             have q41 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q18 8 q14 27 rfl rfl) q40
             have q42 := @Iff.mp _ (Tropic.Good q9 true true q17) (Tropic.Op.leSub q9 q16 q4) (@masterFits _ qi1)
             have q43 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q18 11 q17 27 rfl rfl) q42
             have q44 := Tropic.Lin.plus q9 q18 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q43
             have q45 := Tropic.Lin.plus q9 q18 true q11 (Tropic.Pack.spot (Nat.pow 27 9)) q39 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) q44
             have q48 := fun (q46 : Tropic.Good q9 true true q11) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high q3).n) 0) (¬Tropic.Good q9 true true q5) (Tropic.Op.ltNot q9 q10 q5) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _
               (@Tropic.Step.inv_good q9 q5 q11 rfl _ _) q46)
             have q50 := fun (q1 : ¬q2 ≤ q7) => have q35 := (fun (q33 : ¬Tropic.Good q9 true false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q2 q7) (@Tropic.Step.sign_cover q9 q12 q33)) :);
               have q36 := (Tropic.Lin.ofGood q9 q18 true q11 false q12 (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q9 q18 7 q12 27 rfl rfl) (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.plus q9 q18 true q11
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) q32 (Tropic.Pack.spot (Nat.pow 27 7)) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q30) _ q37 :);
               (Tropic.Lin.finish q9 q18 true q11 true (Tropic.Pack.spot (Nat.pow 27 4)) (@Tropic.spot_intro _ _ 4 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1)
                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                  (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q45) 0
                  (@Tropic.checked q9 q18 _ 27 rfl rfl) q48 :)
             exact Classical.byContradiction q50))
  rw [z.dim_zero,Scale.res_zero,mul_zero,zero_add,bot_sup_eq] at h'
  exact le_antisymm (z.dim_ceiling h) (h'.trans (Zone.dim_image_le ..))

/-- Hence containment whenever second width plus normalized mix budget fits. -/
lemma into_axis {y} (hy : z.Size y)
    {g : Advert z.toPlayhouse} {k} (t : g.Print k) {a M u} (b : z.Scored M u)
    (c : g.width a + u/z.n ≤ₐ[z.G.v] y) :
    ((z.cable k).image (z.spool a)).image (z.motor.strut M) ≤ z.axis y := by
  rw [← sup_eq_left]
  refine (Zone.eq_of_le_of_dim_ge le_sup_left ?_).symm
  rw [z.axis_dim hy]
  exact z.crash_limit hy t b c

lemma axis_strut {x y} (hx : z.Size x) (hy : z.Size y)
    {M u} (b : z.Scored M u) (c : x + u/z.n ≤ₐ[z.G.v] y) :
    (z.axis x).image (z.motor.strut M) ≤ z.axis y :=
  z.into_axis hy (z.cube_print hx) b (by rw [cube_width]; exact c)

lemma axis_widen {x y} (hx : z.Size x) (hy : z.Size y)
    (c : x ≤ₐ[z.G.v] y) : z.axis x ≤ z.axis y := by
  have h := z.axis_strut hx hy z.scored_one (by rw [zero_div,add_zero]; exact c)
  rwa [z.motor.strut_one,Zone.image_id] at h

/-- Dimensions, widening and spool containment. -/
lemma star_on : z.Starry where
  dims := z.axis_dim
  widen := z.axis_widen
  sheath fit t a := by
    have h := z.into_axis (fit.nominal a) t (a := a) z.scored_one (by rw [zero_div,add_zero]; exact .refl _)
    rwa [z.motor.strut_one,Zone.image_id] at h

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma strip_fits {x} (h : 0 ≤ x ∧ x ≤ z.cfg.bar) : z.Size x := by
  change 0 ≤ x ∧ x ≤ z.bar at h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) (Tropic.Step.one q4)) (@Iff.refl _) q2
   have q6 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z.toPlayhouse).u) (Playhouse.high z.toPlayhouse).bar (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   let q8 := Playhouse.bar z.toPlayhouse ^ 2
   have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Playhouse.high z.toPlayhouse).bar) fun h => q8)) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 x q8) (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) }) 1 ((Playhouse.high z.toPlayhouse).bar) 11 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Playhouse.high z.toPlayhouse).bar) fun h => q8)) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 x q8) (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) }) 2 q8 11 rfl rfl
   have q11 := Tropic.Mag.ofPow _ _ _ _ q9 _ _ q10 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8) (Tropic.Step.cmp_z _ _ _ _ q7)
   have q12 := Tropic.Mag.ofUnit _ _ (Scale.v (Playhouse.high z.toPlayhouse).u) _ (Tropic.Mag.negUnit _ _ _ q11)
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q8 _ q10 x _ (@Tropic.spot_intro q4 _ 4 x 11 rfl rfl) (@Tropic.Op.subRow q4 x q8))) _
     (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q9 x _ (@Tropic.spot_intro q4 _ 4 x 11 rfl rfl) (@Tropic.Op.subRow q4 x _))
   have q19 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Playhouse.high z.toPlayhouse).bar) fun h => q8)) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 x q8) (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) }) 3 (Tropic.Op.sub q4 x q8) 11 rfl rfl
   have q21 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Playhouse.high z.toPlayhouse).bar) fun h => q8)) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 x q8) (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) }) 5 (Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar) 11 rfl rfl
   have q22 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) (@Tropic.Op.leSub q4 x _) (And.right h)
   have q26 := fun (q24 : Tropic.Good q4 true true q8) => Tropic.Step.cmp_z _ _ _ _ q7 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q8 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)) (@Tropic.Step.sign_zero q4 q8 (@Tropic.Step.pow_even q4 _ q8 1
     (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)) q24))
   have q31 := fun (q29 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_z _ _ _ _ q7 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q8 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)) q29)
   have q32 := Tropic.Mag.twoMark q4 (Scale.v (Playhouse.high z.toPlayhouse).u)
   have q35 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Playhouse.high z.toPlayhouse).bar) fun h => q8)) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 x q8) (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) }) 0 (Tropic.Step.one q4) 11 rfl rfl
   have q36 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Playhouse.high z.toPlayhouse).bar) fun h => q8)) (Tropic.fork q4 3 (fun h =>
     Tropic.Op.sub q4 x q8) (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
   have q38 := fun (q1 : ¬Playhouse.Size z.toPlayhouse x) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 x q8)) => have q17 := (@Iff.mpr (x ≤ Playhouse.master z.toPlayhouse) (Tropic.Good q4 true true
     (Tropic.Op.sub q4 x q8)) (Tropic.Op.leSub q4 x q8) (@Tropic.Step.sign_cover q4 _ q16) :); (q1 (And.intro (And.left h) q17) :) :); have q20 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q19 (Classical.byContradiction q18) :);
     have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q21 q22) :); have q28 := (fun (q13 : ¬Tropic.Cmp q4
     (Tropic.Step.two q4) q8 (Playhouse.high z.toPlayhouse).bar) => have q15 := (Tropic.Lin.plus q4
     ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Playhouse.high z.toPlayhouse).bar) fun h => q8)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 x q8) (Tropic.fork q4 4
     (fun h => x) fun h => Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) }) true q8 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
     (Tropic.Lin.ofZero _ _ true q8 _ q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q13) :); (Tropic.Lin.finish q4
     ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (Playhouse.high z.toPlayhouse).bar) fun h => q8)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 x q8) (Tropic.fork q4 4
     (fun h => x) fun h => Tropic.Op.sub q4 x (Playhouse.high z.toPlayhouse).bar)) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 2)) q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
     (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q15 _ q23) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q26 :) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q9 (Classical.byContradiction q28) q31 q32 :); have q34 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q12 _ q33) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q9 q7 q6 _ q34 q36 :);
     (Tropic.Mag.finish _ _ q37 :)
   exact Classical.byContradiction q38)

lemma scope_sheet : ScopeLaw (t := z.sheets) z.motor where
  image_strut b hx hy c := by
    rw [z.axis_width hx,z.axis_width hy]
    exact z.axis_strut (z.strip_fits hx.strip) (z.strip_fits hy.strip)
      (z.score_guard b) c

set_option maxHeartbeats 4000000 in
/-- Tracks respect axis filtration with height shift. -/
lemma axis_track {x y} (hx : z.Size x) (hy : z.Size y)
    {A} (ok : z.cfg.OK A) (c : x + z.cfg.ht A ≤ₐ[z.cfg.sharp.v] y) :
    (z.axis x).image (z.base.track A) ≤ z.axis y := by
  rw [← z.motor.strut_table ok]
  have b : z.Scored (z.cfg.table A) (NF.ht A + 2*z.cfg.overhead) := by
    (suffices q0 : ∀ (P : Production), ∀ (S : Shape (Production.frame P).g), ∀ (F : Production.Panel P S), ∀ {x14 : Matrix P.L P.L P.K}, (Integral x14) → ∀ (capture : Finite P.L), @Production.Panel.Budgeted P S F (@Kit.table P.K P.L _
       (Params.table._proof_2 ⟨⟨⟨⟨⟨PUnit.unit, P.toStationField⟩, P.L⟩, capture⟩, P.kit⟩, x14⟩) (@Fintype.ofFinite P.L (Params.table._proof_3 ⟨⟨⟨⟨⟨PUnit.unit, P.toStationField⟩, P.L⟩, capture⟩, P.kit⟩, x14⟩)) P.kit x14) (@HAdd.hAdd ℝ ℝ ℝ _
       (rowHt x14) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 2)) (@Kit.surcharge P.K _ (Params.overhead._proof_2 ⟨⟨PUnit.unit, P.toStationField⟩, P.kit⟩) P.kit))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q5 := z.toPlayhouse
        let q6 := q5.p
        let q15 := Input.shapes (Playhouse.input q5 z.v)
        have q24 := thePanel._proof_3 q5 z.v
        have q25 := piPresent q5 z.v
        have q26 := thePanel._proof_6 q5 z.v
        let q30 := sceneOf q6
        let q33 := (cfg z).L
        let q37 := fixed StationField
        let q38 := (cfg z).k
        let q51 := NF.mat q38 q33 q33
        have q69 := smash._proof_2 z
        have q70 := smash._proof_5 z
        have q71 := smash._proof_6 z
        have q83 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q84 := 2 * Params.overhead (cfg z)
        have q92 := @instMulHy._proof_1 ℝ Real.instMul 2 (Params.overhead (cfg z))
        let q98 := NF.ht A + q84
        have q120 := fun (q1 : ShelfModel.Stage) => have q118 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q116 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
          have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q115 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run i)))).g) (q14 : Rep q12.stage
          (String z).val q13) => have q113 := (fun (q16 : Reidx q12.stage) (q17 : ∀ (i : ShelfModel.Sample), q13 (q16.run i) = q13 (q16.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2
          (q7.run (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _
          ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q13 (q16.run i)) q18 (@Rep.reidx _ q15 _ _ q13 q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q19 :); have q112 := (fun
          (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q12.run (q16.run (q21.run i))))) (q13 (q16.run (q21.run i)))) (q23 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q7) q12) q16) q21) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
          (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q7 (@Reidx.run
          (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16
          (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
          Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
          (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
          (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
          (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q24) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g)
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq
          (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) =>
          Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production)
          (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))))
          (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12)
          (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q25) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
          Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
          (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
          (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q26) q22) => have q110 := (fun (q27 : Reidx q21.stage)
          (q28 : ∀ (i : ShelfModel.Sample), q22 (q27.run i) = q22 (q27.run i)) => have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _
          (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q27)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
          (fixed Scenery) _ q30 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run i)))))).toScenery) (@Transfer.Prog.models_empty q27.stage) q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q31 :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run i)))))).L) (@Transfer.Prog.models_empty q27.stage) q32 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run i)))))).L) q34 q32 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_1 q30) _ q31 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) q37 _ q38 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run i)))))).toStationField) q35 q36 :);
          have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q39 :); have q108 := (fun (q41 : Reidx q27.stage) (q42 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q12.run (q16.run (q21.run (q27.run
          (q41.run i))))))).L (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run i))))))).L (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run i))))))).K) (q43 : Rep q41.stage A q42) => have q44 := (Transfer.Prog.models_push _
          (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run i))))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q27) q41) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q30 _ (fun i =>
          (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run i))))))).toScenery) (@Transfer.Prog.models_empty q41.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q46 :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) q37 _ q38 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run i))))))).toStationField) (@Transfer.Prog.models_empty q41.stage) q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run i))))))).L) q48 (@Transfer.Prog.rep_readType _ _ _ _ _ q46) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run i))))))).L) q49 (@Transfer.Prog.rep_readType _ _ _ _ _ q46) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q51 _ A _ q42 q50 q43 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q52 :); have q65 := (Rep.reidx (@Rep.reidx _ q15 _ _ _
          (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q16) q21) q27) q41 :); have q107 := (fun (q54 : Reidx q41.stage) (q55 : ∀ (i : ShelfModel.Sample), Integral (q42 (q54.run i))) => have q56 := (Rep.reidx (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q27) q41) q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run
          (q21.run (q27.run (q41.run (q54.run i)))))))) (@Transfer.Prog.models_empty q54.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery) (fixed Scenery) _ q30 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run i)))))))).toScenery) (@Transfer.Prog.models_empty q54.stage) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.2.L) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run i)))))))).L)
          (@Transfer.Prog.models_empty q54.stage) q60 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q61 :); have q105 := (fun (q63 : Reidx q54.stage) (q64 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q12.run
          (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).L) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run
          (q63.run i))))))))) (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ q4 _ _ _ q56 q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run
          (q21.run (q27.run (q41.run (q54.run (q63.run i))))))) q66 (Rep.reidx (Rep.reidx q65 q54) q63) :); have q68 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q22 q23 q27) q41) q54) q63 :);
          have q72 := (@Transfer.Prog.models_push.{2, 1} q63.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType
          ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v z.r).val)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
          Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
          (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
          (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
          (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q69) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g)
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq
          (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) =>
          Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production)
          (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))))
          (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12)
          (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q70) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
          Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
          (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
          (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q71) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run
          (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))⟩, q13 (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))⟩) (fun i => q22 (q27.run (q41.run (q54.run (q63.run i))))) q67 q68 :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q30 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).toScenery) (@Transfer.Prog.models_empty q63.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ q4 _ _ _ q56 q63))) :);
          have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) q37 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run
          (q41.run (q54.run (q63.run i))))))))).toStationField) (@Transfer.Prog.models_empty q63.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q2 (q7.run
          (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).L) q75 (@Transfer.Prog.rep_readType _ _ _ _ _ q73) :); have q77 := (@Transfer.Prog.models_assumeProof q63.stage
          ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q37 Transfer.Prog.empty q38) q33) (Params.table._proof_4 (cfg z)) (fun i => ⟨⟨PUnit.unit, (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).toStationField⟩, (q2 (q7.run (q12.run
          (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).L⟩) q64 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_3 q30) _ q73 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K)
          (NF.kits q38) _ ((cfg z).kit) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).kit) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (Params.mat (cfg z)) _ A _ (fun i => q42 (q54.run (q63.run i))) q79 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q42 q43 q54) q63) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
          (Params.table._proof_5 (cfg z) A) _ q80 :); have q82 := (@Transfer.Prog.models_push.{2, 0} q63.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => Matrix
          (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (Params.intGrid (cfg z)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
          Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
          (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
          (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
          (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
          (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q69) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
          (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
          (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
          (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape
          (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape
          (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2)
          (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ))
          (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite
          (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp
          (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production)
          (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))))
          (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12)
          (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q70) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
          Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
          (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
          (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q71)) (Params.table (cfg z) A) (fun i => ⟨⟨⟨PUnit.unit, q2
          (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))⟩, q13 (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))⟩, q22 (q27.run (q41.run (q54.run (q63.run i))))⟩) (fun i => Kit.table (q2 (q7.run
          (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).kit (q42 (q54.run (q63.run i)))) q72 q81 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => StationField) q37 _ q38 _ (fun i => (q2 (q7.run (q12.run
          (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).toStationField) (@Transfer.Prog.models_empty q63.stage) q74 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q73 :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).L) q85 q86 :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q33 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).L) q87 q86 :);
          have q89 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q51 _ A _ (fun i => q42 (q54.run (q63.run i))) q88 (Rep.reidx (@Rep.reidx _ _ _ A q42 q43 q54) q63) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _
          (@NF.ht._proof_1 q38 q33 q33 A) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.ht A) _ (fun i => rowHt (q42 (q54.run (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) q90 :);
          have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q63.stage) (@Transfer.tr_std q63.stage ℝ (Nat.cast 2)) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
          (Params.overhead._proof_3 (cfg z)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q75 q78) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Params.overhead (cfg z)) _ (fun i => Kit.surcharge (q2 (q7.run
          (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).kit) q93 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q84 _ (fun i => Nat.cast 2 * Kit.surcharge (q2 (q7.run (q12.run (q16.run
          (q21.run (q27.run (q41.run (q54.run (q63.run i))))))))).kit) q91 (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q95) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (NF.ht A) q84) _ q96 :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q98 _ (fun i => rowHt (q42 (q54.run (q63.run i))) + Nat.cast 2 * Kit.surcharge (q2 (q7.run (q12.run (q16.run (q21.run (q27.run (q41.run (q54.run
          (q63.run i))))))))).kit) q82 q97 :); have q100 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Budgeted ρ.1.1.2 ρ.1.2 ρ.2) _ _ q99 :); have q103 := (fun (q101 : ShelfModel.Sample) => q0 _ (q13 (q16.run (q21.run (q27.run
          (q41.run (q54.run (q63.run q101))))))) (q22 (q27.run (q41.run (q54.run (q63.run q101))))) (q55 (q63.run q101)) (q64 q101) :); have q104 := (Transfer.finish (Scored z (Params.table (cfg z) A) q98) _ q100 q103 :);
          (Transfer.doneBase q63.stage _ q104 :) :); (Transfer.dischargeProof _ _ _ (id (Params.table._proof_4 (cfg z))) _ (Transfer.tr_fact (IsHFinite q33) _ q62) q105 :) :); (Transfer.dischargeProof _ _ _ ok _ q53 q107 :) :);
          (Transfer.discharge _ _ (Params.mat (cfg z)) _ _ q40 q108 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q22 q22 q23 q23) q110 :) :); (Transfer.discharge _ _ _ _ _ q20 q112 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q15 _ _ _ q13 q13 q14 q14) q113 :) :); (Transfer.discharge _ _ q15 _ _ q11 q115 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q116 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q118 :)
        exact Transfer.doneClose _ _ q120); clear A ok c; intro P S F A ok capture)
    exact F.budgeted_track ok
  apply z.axis_strut hx hy b
  rw [add_div]
  change x + (z.cfg.ht A + 2 * z.cfg.overhead / z.cfg.n) ≤ₐ[z.cfg.sharp.v] y
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (cfg z).toSettings
   let q3 := Scale.v q2.sharp
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := 2 * Params.overhead (cfg z)
   let q6 := q5 / hnatCast q2.n
   let q7 := x + (Params.ht (cfg z) A + q6)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := q7 - y
   let q11 := max q10 0
   let q12 := Tropic.Op.sub q9 q11 q10
   let q13 := max (x + Params.ht (cfg z) A - y) 0
   let q14 := Tropic.Op.sub q9 q13 (x + Params.ht (cfg z) A - y)
   let q15 := Tropic.Step.one q9
   let q16 := (Playhouse.high z.toPlayhouse).toSettings
   let q17 := Scale.v q16.h
   let q18 : (Tropic.Basis q9) := { base := 35, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Params.ht (cfg z) A) (Tropic.fork q9 1 (fun h => q6) fun h => Params.ht (cfg z) A + q6))
                                      (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => x) fun h => q7) (Tropic.fork q9 5 (fun h => q10) fun h => y))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q12) (Tropic.fork q9 8 (fun h => q11) fun h =>
                                      Tropic.Op.sub q9 q11 (Tropic.Step.zero q9))) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Tropic.Step.zero q9) fun h => x + Params.ht (cfg z) A) (Tropic.fork q9 12 (fun h => x + Params.ht
                                      (cfg z) A - y) fun h => q14)))) (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q13) (Tropic.fork q9 15 (fun h => Tropic.Op.sub q9 q13 (Tropic.Step.zero q9)) fun h => q5))
     (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => Params.overhead (cfg z)) fun h => hnatCast q2.T ^ 4) (Tropic.fork q9 19 (fun h => hnatCast q2.n) fun h => q15))) (Tropic.fork q9 23 (Tropic.fork q9 21 (fun h => Tropic.Op.inv q9
     (hnatCast q2.n)) (Tropic.fork q9 22 (fun h => hnatCast q2.T) fun h => q16.bar)) (Tropic.fork q9 25 (Tropic.fork q9 24 (fun h => q17) fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 26 (fun h => q3) fun h =>
     Tropic.Step.cost q9 q3)))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 5 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 y 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q7 35 rfl rfl) (Tropic.Op.subRow q9 q7 y)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) (Tropic.Op.subRow q9 q11 q10)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 0 _ 35 rfl rfl) q6 _ (@Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 2 _ 35 rfl rfl) rfl) _
     (@Tropic.Lin.radd q9 q18 x _ (@Tropic.spot_intro q9 q18 3 x 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 2 _ 35 rfl rfl) q7 _ (Tropic.spot_intro q9 q18 4 q7 35 rfl rfl) rfl)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 35 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl)
     (@Tropic.Op.subRow q9 q11 _))) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 x _ (@Tropic.spot_intro q9 q18 3 x 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 0 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 11 _ 35 rfl rfl) rfl))
   have q24 := Tropic.spot_intro q9 q18 12 (x + Params.ht (cfg z) A - y) 35 rfl rfl
   have q25 := Tropic.spot_intro q9 q18 11 (x + Params.ht (cfg z) A) 35 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro q9 q18 6 y 35 rfl rfl) _ _ q25 (Tropic.Op.subRow q9 (x + Params.ht (cfg z) A) y)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q14 _ (@Tropic.spot_intro q9 q18 13 q14 35 rfl rfl) _ _ q24 q13 _ (@Tropic.spot_intro q9 q18 14 q13 35 rfl rfl) (@Tropic.Op.subRow q9 q13 _))) _
     (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 35 rfl rfl) q13 _ (@Tropic.spot_intro q9 q18 14 q13 35 rfl rfl) (@Tropic.Op.subRow q9 q13 _))
   have q28 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q21) _ q28
   have q31 := Tropic.spot_intro q9 q18 19 (hnatCast q2.n) 35 rfl rfl
   have q33 := @Iff.mp _ (¬Tropic.Cmp q9 q3 (hnatCast q2.T) q15) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q35 := fun (q32 : (Tropic.Good q9 false false (hnatCast q2.T ^ 4) :)) => have q34 := (@Iff.mp (Tropic.Good q9 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q9 false false (hnatCast q2.T))
     (@Tropic.Step.pow_zero_link q9 _ _ 3 rfl) q32 :); (Tropic.Step.cmp_z _ _ _ _ q33 q34 :)
   have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl)
   let q37 := Scale.v q16.r
   let q38 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q3 (Scale.v q2.u)) q37) q17
   have q39 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q36) 4
   have q40 := @Iff.mp _ (¬Tropic.Cmp q9 q3 (hnatCast q2.n) (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q41 := Tropic.Mag.ofInv _ _ _ _ q31 _ _ (@Tropic.spot_intro q9 q18 21 _ 35 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q40)
   have q42 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q41)
   let q44 := Tropic.Step.two q9
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 x _ (@Tropic.spot_intro q9 q18 3 x 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 2 _ 35 rfl rfl) q7 _
     (Tropic.spot_intro q9 q18 4 q7 35 rfl rfl) rfl)) _ q19
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 0 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 2 _ 35 rfl rfl) rfl)) _ q45
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q20) _ (@Tropic.Lin.radd q9 q18 x _ (@Tropic.spot_intro q9 q18 3 x 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 0 _ 35 rfl rfl) _ _ q25 rfl)) _
     (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.rzNeg q9 q18 _ q26) _ (@Tropic.Lin.radd q9 q18 q14 _ (@Tropic.spot_intro q9 q18 13 q14 35 rfl rfl) _ _ q24 q13 _ (@Tropic.spot_intro q9 q18 14 q13 35 rfl rfl) (@Tropic.Op.subRow q9 q13 _)))
   have q48 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47)
   have q52 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q53 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 200000000) (Q 300000000) q15) (@Iff.refl _) (Q_gap q52)
   have q54 := Tropic.Step.cmp_link q9 q37 (Q 300000000) q15 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q53)
   have q57 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q38 _ q37 (@Tropic.Mag.leftMark q9 q38 _ q17 (@Tropic.Mag.rootMark q9 q38)))
   have q61 := Tropic.spot_intro q9 q18 17 (Params.overhead (cfg z)) 35 rfl rfl
   have q63 := Tropic.Op.scaleMul q9 2 (Params.overhead (cfg z)) q5 1 2 rfl (Tropic.Op.castRow q9 2)
   have q64 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 16 q5 35 rfl rfl) _ _ q61 _ _ q63
   have q65 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q64)
   have q73 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q38 _ q37 (@Tropic.Mag.leftMark q9 q38 _ q17 (@Tropic.Mag.rootMark q9 q38)))
   have q75 := Tropic.Mag.ofUnit _ _ q38 _ (@Tropic.Mag.negUnit q9 q18 _ (@Tropic.Mag.ofPow q9 q18 _ _ (@Tropic.spot_intro q9 q18 22 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 18 _ 35 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q9 q3 _ q15 q33)))
   have q79 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q16.bar q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q80 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q18 23 _ 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (@Tropic.Step.cmp_z q9 _ _ q15 q79)
     (@Tropic.Mag.rightMark q9 q38 _ q37 (@Tropic.Mag.leftMark q9 q38 _ q17 (@Tropic.Mag.rootMark q9 q38)))
   have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 23 _ 35 rfl rfl) q79 q54 _ q80 (@Tropic.checked q9 q18 _ 35 rfl rfl)
   have q82 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q83 := @Iff.mp _ (¬Tropic.Cmp q9 q37 q17 q15) (@Iff.refl _) (And.left (And.right q82))
   have q84 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q18 25 _ 35 rfl rfl) (@Tropic.Mag.rightMark q9 q38 _ q17 (@Tropic.Mag.rootMark q9 q38))
   have q85 := Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.weak q9 q18 q38 q44 q17 _ (Tropic.spot_intro q9 q18 24 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 25 _ 35 rfl rfl) (@Tropic.Step.cost_lb q9 q17)
     (@Tropic.Step.cmp_z q9 q37 q17 q15 q83) (@Tropic.Mag.twoMark q9 q38))
   have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q36) _ q85
   have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 24 q17 35 rfl rfl) q83 q54 _ q86 (@Tropic.checked q9 q18 _ 35 rfl rfl)
   have q89 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q18 27 _ 35 rfl rfl) q57
   have q90 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q3 q15) (@Iff.refl _) (@And.right _ _ (And.right q82))
   have q91 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q9 q18 26 q3 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 27 _ 35 rfl rfl) (Tropic.Step.cost_lb q9 q3) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q9 q38)
   have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q36) _ (Tropic.Mag.plus _ _ _ _ q89 _ q91)
   have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 26 q3 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q82))) q54 _ q92
     (@Tropic.checked q9 q18 _ 35 rfl rfl)
   have q100 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 35 rfl rfl) q11 _
     (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) (@Tropic.Op.subRow q9 q11 _)))
   have q101 := Tropic.spot_intro q9 q18 10 (Tropic.Step.zero q9) 35 rfl rfl
   have q102 := Tropic.Lin.ofGood _ _ false q11 false _ _ q101 rfl
   have q128 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 35 17)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) 1))) 35 rfl rfl
   have q135 := Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.times q9 q18 q38 _ (@Tropic.Mag.strong q9 q18 q38 q3 q15 _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 22 _ 35 rfl rfl) q33 q54) 4)
   have q145 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q9 q18 9 _ 35 rfl rfl) (Tropic.Op.maxY q9 q10 (Tropic.Step.zero q9))
   have q146 := Tropic.spot_intro q9 q18 15 (Tropic.Op.sub q9 q13 (Tropic.Step.zero q9)) 35 rfl rfl
   have q152 := Tropic.Op.maxX q9 (x + Params.ht (cfg z) A - y) (Tropic.Step.zero q9)
   have q156 := fun (q1 : ¬AlmostLE q3 q7 y) => have q51 := (fun (q50 : ¬Tropic.Cmp q9 q3 q15 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q50) :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q54 :);
     have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) (Classical.byContradiction q51) q54 q57 :); have q95 := (fun (q49 : Tropic.Cmp q9 q44 q11 q6) =>
     have q56 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q18 16 q5 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 21 _ 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) (Tropic.Op.divRow q9 q5 (hnatCast q2.n))
     (Tropic.Step.cmp_link _ _ _ _ q49 q55) :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q56) _ q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q42) _ q59 :); have q69 := (fun
     (q67 : Tropic.Good q9 false false q5) => Tropic.Step.cmp_link _ _ _ _ q49 q55 (@Tropic.Step.prod_left q9 q5 _ q6 (Tropic.Op.divRow q9 q5 (hnatCast q2.n)) q67) :); have q71 := (fun (q62 : ¬Tropic.Cmp q9 q44 q5 (Params.overhead
     (cfg z))) => have q66 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q61 q62) 2 :); (Tropic.Lin.finish q9 q18 false q5 true (Tropic.Pack.spot (Nat.pow 35 16))
     (Tropic.spot_intro q9 q18 16 q5 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 17)) 2))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) 2)) (Tropic.Lin.plus _ _ _ _ _ q65 _ q66) 0 (@Tropic.checked q9 q18 _ 35 rfl rfl) q69 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q71) q69 :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) (@And.right _ _ (@Params.overhead_mod _)) q72 q73 :); have q76 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q9 q18 q38 _ (@Tropic.Mag.strong q9 q18 q38 q3 q15 _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 22 _ 35 rfl rfl) q33 q54) 4) _ (@Tropic.Mag.plus q9 q18 q38 _
     (@Tropic.Mag.weak q9 q18 q38 q44 q11 _ (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q49 q55 (@Tropic.Mag.twoMark q9 q38)) _ (@Tropic.Mag.weak q9 q18 q38 q44 q5 _
     (Tropic.spot_intro q9 q18 16 q5 35 rfl rfl) _ _ q61 (Classical.byContradiction q71) q69 (@Tropic.Mag.twoMark q9 q38))) :); have q77 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) _ q76 :);
     have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q18 18 _ 35 rfl rfl) _ _ q31 q40 q35 _ (Tropic.Mag.plus _ _ _ _ q60 _ q77) (@Tropic.checked q9 q18 _ 35 rfl rfl) :); have q88 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q78 q81) q87 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q93) :) :); have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q95 :);
     have q97 := (Tropic.Lin.plus _ _ _ _ _ q48 (Tropic.Pack.spot (Nat.pow 35 1)) q96 :); have q107 := (fun (q99 : ¬Tropic.Good q9 false false q12) => have q103 := (Tropic.Op.maxComp q9 q10 (Tropic.Step.zero q9) q99 :);
     have q104 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (@Tropic.spot_intro q9 q18 9 _ 35 rfl rfl) q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q102 (Tropic.Pack.spot (Nat.pow 35 9)) q104 :);
     (Tropic.Lin.finish q9 q18 false q11 false (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9))
     (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q105) 0
     (@Tropic.checked q9 q18 _ 35 rfl rfl) q55 :) :); have q109 := (fun (q98 : Tropic.Cmp q9 q44 q11 q12) => Tropic.Step.cmp_link _ _ _ _ q98 q55 (Classical.byContradiction q107) :); have q110 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q18 7 q12 35 rfl rfl) q109 :); have q113 := (fun (q111 : Tropic.Cmp q9 q44 q11 q13) => have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 14 q13 35 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) c) (Tropic.Step.cmp_link _ _ _ _ q111 q55) _ (@Tropic.Mag.plus q9 q18 q3 _ (@Tropic.Mag.weak q9 q18 q3 q3 q15 _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) q11 _
     (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) (Classical.byContradiction q51) q54 (@Tropic.Mag.rootMark q9 q3)) _ (@Tropic.Mag.weak q9 q18 q3 q44 q11 _ (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) q13 _
     (Tropic.spot_intro q9 q18 14 q13 35 rfl rfl) q111 q55 (@Tropic.Mag.twoMark q9 q3))) (@Tropic.checked q9 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :) :); have q114 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q18 14 q13 35 rfl rfl) q113 :); have q119 := (fun (q43 : ¬Tropic.Cmp q9 q44 q11 q14) => have q115 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q18 13 q14 35 rfl rfl) q43 :);
     have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q110 _ q116 :);
     (Tropic.Lin.finish q9 q18 false q11 false (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot
     (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))))) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 13)))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q117) 0 (@Tropic.checked q9 q18 _ 35 rfl rfl) q55 :) :); have q120 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q55 :); have q140 := (fun
     (q30 : Tropic.Promo q9 true q14 q6) => have q121 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q30) q120 :); have q122 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q18 16 q5 35 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 21 _ 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) (Tropic.Op.divRow q9 q5 (hnatCast q2.n)) q121 :); have q126 := (fun (q124 : Tropic.Good q9 false false q5) => Tropic.Step.cmp_link _ q44 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q30) q120 (@Tropic.Step.prod_left q9 q5 _ q6 (Tropic.Op.divRow q9 q5 (hnatCast q2.n)) q124) :); have q130 := (fun (q123 : ¬Tropic.Cmp q9 q44 q5 (Params.overhead (cfg z))) =>
     have q127 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q61 q123) 2 :); (Tropic.Lin.finish q9 q18 false q5 true (Tropic.Pack.spot (Nat.pow 35 16))
     (Tropic.spot_intro q9 q18 16 q5 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 17)) 2))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) 2)) (Tropic.Lin.plus _ _ _ _ _ q65 _ q127) 0 q128 q126 :) :); have q131 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) q126 :);
     have q132 := (Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ (Tropic.spot_intro q9 q18 20 q15 35 rfl rfl) (@And.right _ _ (@Params.overhead_mod _)) q131 q73 :); have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q122) _
     (Tropic.Mag.plus _ _ _ _ q58 _ q132) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q42) _ q133 :); have q136 := (Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.plus q9 q18 q38 _
     (@Tropic.Mag.weak q9 q18 q38 q44 q11 _ (Tropic.spot_intro q9 q18 8 q11 35 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 13 q14 35 rfl rfl) (Classical.byContradiction q119) q55 (Tropic.Mag.twoMark q9 q38)) _ (@Tropic.Mag.plus q9 q18 q38 _
     (@Tropic.Mag.weak q9 q18 q38 q44 q5 _ (Tropic.spot_intro q9 q18 16 q5 35 rfl rfl) _ _ q61 (Classical.byContradiction q130) q126 (Tropic.Mag.twoMark q9 q38)) _ (@Tropic.Mag.weak q9 q18 q38 q44 q14 _
     (Tropic.spot_intro q9 q18 13 q14 35 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q30) q120 (Tropic.Mag.twoMark q9 q38)))) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q9 q18 18 _ 35 rfl rfl) _ _ q31 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q35 _ (Tropic.Mag.plus _ _ _ _ q134 _ q136) (@Tropic.checked q9 q18 _ 35 rfl rfl) :);
     have q138 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q81) q87 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q93) :) :); have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q141 :); have q143 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q107) :); have q144 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q18 7 q12 35 rfl rfl) q143 :); have q147 := (Tropic.Op.maxComp q9 (x + Params.ht (cfg z) A - y) (Tropic.Step.zero q9) q120 :);
     have q148 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q13 (Tropic.Step.zero q9)) true q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 9)) q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
     (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q146 q148) :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q144 _ q149 :); have q154 := (fun (q151 : Tropic.Good q9 true true q14) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q55 (Tropic.Step.sign_zero _ q14 q152 q151) :);
     (Tropic.Lin.finish q9 q18 true q14 true (Tropic.Pack.spot (Nat.pow 35 13)) (@Tropic.spot_intro _ _ 13 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot
        (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12))
        (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))))))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 15)))))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q150) 0 (@Tropic.checked q9 q18 _ 35 rfl rfl) q154 :)
   exact Classical.byContradiction q156)

/-- No-loss lower bound even with radix placement specified up to precision.
Trim first width for exact separation (same zone); tape bounds give end room. -/
lemma axis_pair {x y} (hx : z.Size x) (hy : z.Size y) {m : ℕˢ}
    (p : 0 < m) (e : z.cfg.logSize m =ₐ[z.G.v] x) :
    (z.axis x).dim + (z.axis y).dim ≤
      (z.axis x ⊔ (z.axis y).image (z.base.track (z.cfg.natMat m))).dim := by
  let w := min x (z.cfg.logSize m)
  have he : w =ₐ[z.G.v] x := by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := min x (Params.logSize (cfg z) m)
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Tropic.Op.sub q4 x q2
                                           let q6 := q2 - x
                                           let q7 := hlog (hnatCast m) / hnatCast (cfg z).n
                                           let q8 := Tropic.Step.one q4
                                           let q9 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => x) fun h => q6)) (Tropic.fork q4 5
                                             (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 q7 q2) fun h => q7) (Tropic.fork q4 6 (fun h => Params.logSize (cfg z) m - x) fun h => q8)) }
                                           have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 x 13 rfl rfl) (Tropic.Op.subRow q4 x q2)
                                           have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 x 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) (Tropic.Op.subRow q4 q2 x)
                                           have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (Tropic.Lin.rzNeg _ _ _ q11)
                                           let q14 := Tropic.Step.two q4
                                           have q15 := Tropic.spot_intro q4 q9 6 (Params.logSize (cfg z) m - x) 13 rfl rfl
                                           have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 4 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) q7 _
                                             (@Tropic.spot_intro q4 q9 5 q7 13 rfl rfl) (@Tropic.Op.subRow q4 q7 q2)) _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ q15 x _ (Tropic.spot_intro q4 q9 2 x 13 rfl rfl) q7 _
                                             (@Tropic.spot_intro q4 q9 5 q7 13 rfl rfl) (@Tropic.Op.subRow q4 q7 x)))
                                           have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q17
                                           have q21 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                           have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 300000000) (Q 400000000) q8) (@Iff.refl _) (Q_gap q21)
                                           have q23 := Tropic.Step.cmp_link q4 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
                                           have q44 := fun (q1 : ¬AlmostEq (Scale.v (G z)) q2 x) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 (Scale.v (G z)) q8 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :);
                                             have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 7 q8 13 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q9 3 q6 13 rfl rfl) (Classical.byContradiction q20) q23 (Tropic.Mag.rootMark q4 (Scale.v (G z))) :); have q40 := (fun (q13 : Tropic.Cmp q4 q14 q6 q5) =>
                                             have q25 := (Tropic.Op.minComp q4 x q7 (Tropic.Step.cmp_link _ _ _ _ q13 q24) :); have q26 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q7 q2) true q25 :);
                                             have q27 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q4 q9 4 _ 13 rfl rfl) q26 :); have q32 := (fun (q30 : Tropic.Good q4 true true q5) => have q31 := (Tropic.Step.sign_zero _ q5
                                             (Tropic.Op.minX q4 x q7) q30 :); (Tropic.Step.cmp_link _ _ _ _ q13 q24 q31 :) :); have q34 := (fun (q16 : ¬Tropic.Promo q4 false q5 (Params.logSize (cfg z) m - x)) =>
                                             have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q27 (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q16) :);
                                             have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q18) _ q28 :); (Tropic.Lin.finish q4 q9 true q5 true (Tropic.Pack.spot (Nat.pow 13 0))
                                             (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                             (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 13 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 6)))) q29 0
                                             (@Tropic.checked q4 q9 _ 13 rfl rfl) q32 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34) :); have q36 := (Tropic.Step.cmp_link _ q14 _ _ q35
                                             (Tropic.Step.cmp_link _ _ _ _ q13 q24) :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.plus q4 q9 _ _ (@Tropic.Mag.weak q4 q9 _ q14 q6 _ (Tropic.spot_intro q4 q9 3 q6 13 rfl rfl) q5 _
                                             (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) q13 q24 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q9 _ q14 q5 _ (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) _ _ q15 q35
                                             (Tropic.Step.cmp_link _ _ _ _ q13 q24) (@Tropic.Mag.twoMark q4 _))) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q4 q9 7 q8 13 rfl rfl) (@Iff.mp _ _
                                             (@Iff.refl _) e) q36 _ q38 (@Tropic.checked q4 q9 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                             (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q12) (Tropic.Pack.spot (Nat.pow 13 0)) q41 :);
                                             (Tropic.Lin.finish q4 q9 false q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.spot (Nat.pow 13 0))) q42 0
                                                (@Tropic.checked q4 q9 _ 13 rfl rfl) q24 :)
                                           exact Classical.byContradiction q44)
  have hw : z.Size w := by
    have l := (z.cfg.ht_nonneg _).trans (z.cfg.ht_natMat m)
    unfold w; (set_option backward.isDefEq.respectTransparency false in
               let q2 := min x (Params.logSize (cfg z) m)
               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
               let q6 := Tropic.Op.sub q5 x q2
               have q8 := Tropic.Op.leSub q5 q2 (Playhouse.bar z.toPlayhouse ^ 2 :)
               let q10 := Tropic.Op.sub q5 q2 (Playhouse.bar z.toPlayhouse ^ 2)
               have q11 := Tropic.Op.subRow q5 q2 (Playhouse.bar z.toPlayhouse ^ 2 :)
               let q12 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => x) fun h => q10)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                 Playhouse.bar z.toPlayhouse ^ 2) fun h => Tropic.Op.sub q5 x (Playhouse.bar z.toPlayhouse ^ 2)) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 (hlog (hnatCast m) / hnatCast (cfg z).n) q2) fun h => hlog (hnatCast m) / hnatCast
                 (cfg z).n)) }
               have q13 := Tropic.spot_intro q5 q12 4 (Playhouse.bar z.toPlayhouse ^ 2 :) 13 rfl rfl
               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 3 q10 13 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q5 q12 1 q2 13 rfl rfl) q11
               have q15 := Tropic.Op.subRow q5 x (Playhouse.bar z.toPlayhouse ^ 2 :)
               have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 13 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q5 q12 2 x 13 rfl rfl) q15
               have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q16
               have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 0 q6 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) x _ (@Tropic.spot_intro q5 _ 2 x 13 rfl rfl)
                 (@Tropic.Op.subRow q5 x q2))) _ q17
               have q19 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl) (@Tropic.Op.minX q5 x _)
               have q20 := Tropic.spot_intro q5 q12 5 (Tropic.Op.sub q5 x (Playhouse.bar z.toPlayhouse ^ 2) :) 13 rfl rfl
               have q21 := Tropic.Op.leSub q5 x (Playhouse.bar z.toPlayhouse ^ 2 :)
               have q22 := @Iff.mp (x ≤ Playhouse.master z.toPlayhouse) (Tropic.Good q5 true true (Tropic.Op.sub q5 x (Playhouse.bar z.toPlayhouse ^ 2)) :) q21 (And.right hx)
               have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q20 q22)
               have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q18) _ q23
               have q26 := fun (q9 : ¬Tropic.Good q5 true true q10) => Tropic.Lin.finish q5 q12 true q10 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q5 _ 3 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                 (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q24 0
                 (@Tropic.checked q5 q12 _ 13 rfl rfl) q9
               have q27 := @Iff.mpr (q2 ≤ Playhouse.master z.toPlayhouse) (Tropic.Good q5 true true q10) q8 (Classical.byContradiction q26)
               have q31 := Tropic.Lin.ofGood _ _ true q2 false _ _ (@Tropic.spot_intro q5 q12 7 _ 13 rfl rfl) l
               have q32 := Tropic.spot_intro q5 q12 6 (Tropic.Op.sub q5 (hlog (hnatCast m) / hnatCast (cfg z).n) q2) 13 rfl rfl
               have q43 := Tropic.Lin.ofGood _ _ true q2 false _ _ (Tropic.spot_intro q5 q12 2 x 13 rfl rfl) (And.left hx)
               have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 x 13 rfl rfl) (Tropic.Op.subRow q5 x q2)
               have q47 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 1))) 13 rfl rfl
               have q49 := fun (q1 : ¬Playhouse.Size z.toPlayhouse q2) => have q29 := (fun (q7 : Tropic.Good q5 false false q2) => have q28 := (@And.intro (0 ≤ q2) _ (Tropic.Step.of_zero q5 q2 false q7) q27 :); (q1 q28 :) :);
                 have q37 := (fun (q36 : Tropic.Good q5 true false q2) => q1 (@And.intro _ _ q36 q27) :); have q39 := (fun (q30 : ¬Tropic.Good q5 false false q6) => have q33 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 (hlog
                 (hnatCast m) / hnatCast (cfg z).n) q2) true (@Tropic.Op.minComp q5 x _ q30) :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 7)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))
                 (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q32 q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 13 rfl rfl) q2 _
                 (Tropic.spot_intro q5 q12 1 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ q34 :); (Tropic.Lin.finish q5 q12 true q2 false (Tropic.Pack.spot (Nat.pow 13 1))
                 (Tropic.spot_intro q5 q12 1 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q35 0 (@Tropic.checked q5 q12 _ 13 rfl rfl) q37 :) :); have q41 := (fun (q3 : Tropic.Cmp q5
                 (Tropic.Step.two q5) q2 q6) => Tropic.Step.cmp_link _ _ _ _ q3 q29 (Classical.byContradiction q39) :); have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 0 q6 13 rfl rfl) q41 :);
                 have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 2)) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q42 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q45) _ q44 :);
                 (Tropic.Lin.finish q5 q12 true q2 false (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q12 1 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                    (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q46 0 q47 q37 :)
               exact Classical.byContradiction q49)
  have ex : z.axis w = z.axis x :=
    le_antisymm (z.axis_widen hw hx he.le) (z.axis_widen hx hw he.symm.le)

  rw [← ex,z.axis_dim hw,z.axis_dim hy, ← z.motor.slide_track]
  exact z.pair_through hw hy p (min_le_right ..) (by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := z.toPlayhouse
     let q3 := Playhouse.widthTape q2
     let q4 : (NSA.Obj.El (fixed ℝ)) := 1 / hnatCast (Playhouse.n q2)
     let q5 := q3 + q4
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Q 500000000
     let q10 := Params.logSize (cfg z) m - x
     let q11 := Tropic.Step.one q8
     let q12 : (Hy ℝ) := hnatCast (cfg z).n
     let q13 := Tropic.Op.inv q8 q12
     let q14 : (Hy ℝ) := hnatCast StageSize.rolls
     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q16 := q14 / 2
     let q17 := Tropic.Op.sub q8 q16 q3
     let q18 := Playhouse.bar q2 ^ 2
     let q19 := Tropic.Op.sub q8 x q18
     let q20 := Tropic.Op.sub q8 y q18
     let q21 := (Playhouse.high q2).toSettings
     let q22 := q21.bar
     let q23 := Scale.v StageSize.R
     let q24 := Scale.v q21.h
     let q25 : (Tropic.Basis q8) := { base := 71, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q11) fun h => q9)) (Tropic.fork q8 3 (fun h => y) (Tropic.fork q8 4
                                        (fun h => hlog (hnatCast m) / q12) fun h => y + Params.logSize (cfg z) m))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q4) (Tropic.fork q8 7 (fun h => q13) fun h => q3)) (Tropic.fork q8 9 (fun h =>
                                        q5) (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 (y + Params.logSize (cfg z) m) q5) fun h => q16)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => q14) (Tropic.fork q8 13
       (fun h => q17) fun h => q19)) (Tropic.fork q8 15 (fun h => q18) (Tropic.fork q8 16 (fun h => x) fun h => q20))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 q14 q9) (Tropic.fork q8 19 (fun h => q22) fun h =>
       Tropic.Step.cost q8 q23)) (Tropic.fork q8 21 (fun h => q23) (Tropic.fork q8 22 (fun h => q24) fun h => Tropic.Op.sub q8 q22 q23)))) }
     have q26 := Tropic.Op.scaleMul _ _ _ q4 _ _ (Tropic.Op.divRow q8 q11 q12) (Tropic.Op.oneRow q8)
     have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q25 6 q4 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 7 q13 71 rfl rfl) _ _ q26
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 _ _ (@Tropic.Lin.radd q8 _ y _ (@Tropic.spot_intro q8 _ 3 y 71 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 4 _ 71 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 5 _ 71 rfl rfl) rfl) 2) _
       (Tropic.Lin.rzTimes _ _ _ q27 2)
     have q29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q25 _ (@Tropic.Lin.radd q8 q25 q3 _ (@Tropic.spot_intro q8 q25 8 q3 71 rfl rfl) q4 _ (Tropic.spot_intro q8 q25 6 q4 71 rfl rfl) q5 _
       (@Tropic.spot_intro q8 q25 9 q5 71 rfl rfl) rfl)) 2
     have q30 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q25 _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 10 _ 71 rfl rfl) q5 _ (@Tropic.spot_intro q8 q25 9 q5 71 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 5 _ 71 rfl rfl)
       (@Tropic.Op.subRow q8 _ q5))) 2
     have q31 := Tropic.Op.flipMul q8 q14 (Tropic.Op.inv q8 2) q16 (Tropic.Op.divRow q8 q14 2)
     have q32 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
     have q33 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q25 11 q16 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 12 q14 71 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q31 q32)
     have q34 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33)
     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q25 _ (@Tropic.Lin.radd q8 q25 q17 _ (@Tropic.spot_intro q8 q25 13 q17 71 rfl rfl) q3 _ (@Tropic.spot_intro q8 q25 8 q3 71 rfl rfl) q16 _
       (Tropic.spot_intro q8 q25 11 q16 71 rfl rfl) (@Tropic.Op.subRow q8 q16 q3)) 2) _ (@Tropic.Lin.rzTimes q8 q25 _ (@Tropic.Lin.radd q8 q25 q19 _ (@Tropic.spot_intro q8 q25 14 q19 71 rfl rfl) q18 _
       (@Tropic.spot_intro q8 q25 15 q18 71 rfl rfl) x _ (@Tropic.spot_intro q8 q25 16 x 71 rfl rfl) (@Tropic.Op.subRow q8 x q18)) 2)
     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q25 _ (@Tropic.Lin.radd q8 q25 q10 _ (@Tropic.spot_intro q8 q25 0 q10 71 rfl rfl) x _ (@Tropic.spot_intro q8 q25 16 x 71 rfl rfl) _ _
       (@Tropic.spot_intro q8 q25 4 _ 71 rfl rfl) (@Tropic.Op.subRow q8 _ x)) 2) _ (@Tropic.Lin.rzNeg q8 q25 _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 18 _ 71 rfl rfl) q9 _ (@Tropic.spot_intro q8 q25 2 q9 71 rfl rfl) q14 _
       (Tropic.spot_intro q8 q25 12 q14 71 rfl rfl) (@Tropic.Op.subRow q8 q14 q9)))
     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q25 _ (@Tropic.Lin.radd q8 q25 q20 _ (@Tropic.spot_intro q8 q25 17 q20 71 rfl rfl) q18 _ (@Tropic.spot_intro q8 q25 15 q18 71 rfl rfl) y _
       (@Tropic.spot_intro q8 q25 3 y 71 rfl rfl) (@Tropic.Op.subRow q8 y q18)) 2) _ q36
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
     let q40 := Tropic.Step.zero q8
     have q42 := fun (q39 : ¬Tropic.Good q8 true false q13) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q21.n) 0) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 q40 q12) (@And.left _ _ (@Settings.on_n q21)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q8 q12 q13 rfl _ _) (@Tropic.Step.sign_cover q8 q13 q39))
     have q43 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q25 7 q13 71 rfl rfl) (Classical.byContradiction q42)
     have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 7)) q43 2
     have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q38) _ q44
     have q51 := @Iff.mp _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q16 q3) (@And.left _ _ (@Playhouse.tape q2 qi1))
     have q52 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q25 13 q17 71 rfl rfl) q51
     have q53 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))) q52 2
     let q56 := Tropic.Step.two q8
     have q57 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     let q58 := Q 400000000
     have q59 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 300000000) q58 q11) (@Iff.refl _) (Q_gap q57)
     have q60 := Tropic.Step.cmp_link q8 q24 q58 q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q59)
     have q61 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q21.u) q22 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q21))
     have q62 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q25 19 q22 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 15 q18 71 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q61)
     let q63 := Tropic.Mag.join q8 q58 q23
     have q64 := Tropic.spot_intro q8 q25 20 (Tropic.Step.cost q8 q23) 71 rfl rfl
     have q65 := Tropic.Mag.rightMark q8 q63 q58 q23 (Tropic.Mag.rootMark q8 q63)
     have q66 := Tropic.Mag.marked q8 q25 q63 q23 (Tropic.Pack.spot (Nat.pow 71 20)) q64 q65
     have q67 := Tropic.Mag.times q8 q25 q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) q66 2
     have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q62) _ q67
     have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q25 _ _ (@Tropic.Mag.ofOne q8 q25 _ (Tropic.spot_intro q8 q25 1 q11 71 rfl rfl))) _ q68
     have q72 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q22 q23) (@And.left _ _ (@Playhouse.facts q2)))
     have q73 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q8 q25 23 _ 71 rfl rfl) q72
     have q76 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q21)))
     have q77 := @Iff.mp (0 < q22) (¬Tropic.Good q8 true true q22) (Tropic.Op.ltNot q8 q40 q22) q76
     have q79 := fun (q70 : ¬Tropic.Promo q8 true q22 q23) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q25 21 q23 71 rfl rfl) q70 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 71 21))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q25 _ q22 _ (@Tropic.Lin.radd q8 q25 _ _
       (@Tropic.spot_intro q8 q25 23 _ 71 rfl rfl) q23 _ (Tropic.spot_intro q8 q25 21 q23 71 rfl rfl) q22 _ (Tropic.spot_intro q8 q25 19 q22 71 rfl rfl) (@Tropic.Op.subRow q8 q22 q23))) _ q74 :);
       (Tropic.Lin.finish q8 q25 true q22 true (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.spot_intro q8 q25 19 q22 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot
          (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))))) q75 0
          (@Tropic.checked q8 q25 _ 71 rfl rfl) q77 :)
     have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
     have q81 := Tropic.Step.cmp_link _ q56 _ _ q80 (Tropic.Step.cmp_z _ _ _ _ q61)
     have q82 := Tropic.Mag.weak q8 q25 q63 q56 q23 (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.spot_intro q8 q25 21 q23 71 rfl rfl) (Tropic.Step.cost q8 q23) (Tropic.Pack.spot (Nat.pow 71 20)) q64 (Tropic.Step.cost_lb q8 q23) q81
       (Tropic.Mag.twoMark q8 q63)
     have q83 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
     have q84 := @Iff.mp _ (¬Tropic.Cmp q8 q58 q9 q11) (@Iff.refl _) (Q_gap q83)
     have q88 := Tropic.checked q8 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 1))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) 2)))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 21)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 71 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 19)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))))))) 71 rfl rfl
     have q90 := @Iff.mp _ (¬Tropic.Cmp q8 q23 q24 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q91 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q63)
     have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q25 22 q24 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 1 q11 71 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q90) q91
     have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 1 q11 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 22 q24 71 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q60 _ q92
       (@Tropic.checked q8 q25 _ 71 rfl rfl)
     have q95 := fun (q55 : Tropic.Cmp q8 q56 q9 q18) => have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q25 2 q9 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 15 q18 71 rfl rfl) q55 (Tropic.Step.cmp_z _ _ _ _ q84)
       (Tropic.Mag.twoMark q8 q63) :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q25 q63 _ (@Tropic.Mag.weak q8 q25 q63 q56 q22 _ (Tropic.spot_intro q8 q25 19 q22 71 rfl rfl) q23 _
       (Tropic.spot_intro q8 q25 21 q23 71 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.twoMark q8 q63)) 2) _ q85 :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q82 2) _ q86 :);
       have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 1 q11 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 2 q9 71 rfl rfl) q84 q60 _ (Tropic.Mag.plus _ _ _ _ q69 _ q87) q88 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q93) :)
     have q96 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q25 15 q18 71 rfl rfl) q95
     have q97 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15))) q96 4
     have q98 := @Iff.mp (x ≤ Playhouse.master q2) (Tropic.Good q8 true true q19) (Tropic.Op.leSub q8 x q18) (And.right hx)
     have q99 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q25 14 q19 71 rfl rfl) q98
     have q100 := Tropic.Lin.times q8 q25 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))) q99 2
     have q101 := @Iff.mp (y ≤ Playhouse.master q2) (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 y q18) (And.right hy)
     have q102 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q25 17 q20 71 rfl rfl) q101
     have q103 := Tropic.Lin.times q8 q25 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))) q102 2
     have q106 := Tropic.spot_intro q8 q25 18 (Tropic.Op.sub q8 q14 q9) 71 rfl rfl
     have q107 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q14 q9) (@QN_cast _))
     have q114 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (G z)) q11 q10) (@Iff.refl _) e
     have q115 := Tropic.Mag.strong _ _ (Scale.v (G z)) _ _ _ (Tropic.spot_intro q8 q25 1 q11 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 2 q9 71 rfl rfl) q84 q60
     have q117 := Tropic.checked q8 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2)))))) 71 rfl rfl
     have q119 := fun (q1 : ¬y + Params.logSize (cfg z) m ≤ q5) => have q48 := (fun (q46 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 (y + Params.logSize (cfg z) m) q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ q5)
       (@Tropic.Step.sign_cover q8 _ q46)) :); have q49 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q8 q25 10 _ 71 rfl rfl) (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 71 10)) q49 2 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q45 _ (Tropic.Lin.plus _ _ _ _ _ q50 _ q53) :); have q111 := (fun (q6 : ¬Tropic.Promo q8 true q9 q10) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q8 q25 0 q10 71 rfl rfl) q6 :); have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 0))) q104 2 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ q105 (Tropic.Pack.spot (Nat.pow 71 18))
       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q106 q107) :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q97 _ q100) _ (Tropic.Lin.plus _ _ _ _ _ q103 _ q108) :); (Tropic.Lin.finish q8 q25 true q9 true (Tropic.Pack.spot
       (Nat.pow 71 2)) (@Tropic.spot_intro q8 _ 2 q9 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 5)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 8)) (Tropic.Pack.spot
       (Nat.pow 71 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 10)) (Tropic.Pack.spot
       (Nat.pow 71 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 5))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 12)) 1))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))) 2)
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.Pack.spot (Nat.pow 71 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 16)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 17)) (Tropic.Pack.spot (Nat.pow 71 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 4)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18))
       (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 12))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 7)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 10)) 2)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15))) 4) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 71 14))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 0))) 2)
       (Tropic.Pack.spot (Nat.pow 71 18)))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q109) 0 (@Tropic.checked q8 q25 _ 71 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q40 q9) (@And.left _ _ (@Q_large _))) :) :);
       have q112 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111) :); have q113 := (Tropic.Step.cmp_link _ q56 _ _ q112 (Tropic.Step.cmp_z _ _ _ _ q84) :); have q116 := (Tropic.Mag.weak _ _ _ q56 _ _
       (Tropic.spot_intro q8 q25 2 q9 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 0 q10 71 rfl rfl) q112 (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q8 (Scale.v (G z))) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q25 0 q10 71 rfl rfl) _ _ (Tropic.spot_intro q8 q25 1 q11 71 rfl rfl) q114 q113 _ (Tropic.Mag.plus _ _ _ _ q115 _ q116) q117 :); (Tropic.Mag.finish _ _ q118 :)
     exact Classical.byContradiction q119))
