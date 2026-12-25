-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Trim
public import OAI.NumberTheory.EllipticRank.Ambient.Souvenirs
public import OAI.NumberTheory.EllipticRank.Arrow.Home

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

/-- Bundle core raw systems and signed souvenirs. Used to assemble the flux request;
applying Flux needs the geometry setup too. -/
structure Roost extends Playhouse where
  piece : Showpiece toPlayhouse
  ready : piece.Ready
  t : Souvenirs toPlayhouse
  signed : piece.Signed t

/-- Budget for bit lists. -/
abbrev notches := SlackN 630000000
/-- Mesh parameter for looking at slots in the guards. -/
abbrev rowCount := EjN 18

namespace Roost
variable (z : Roost)

/-- High solo. -/
abbrev H := z.piece.plates .high .solo
/-- Middle chorus. -/
abbrev M := z.piece.plates .mid .big

/-- Digit-system hypotheses available at every view and rack. -/
abbrev marquee (v r) : Marquee (z.piece.plates v r) where
  roomy := rfl
  grid := z.piece.grid v r
  W := StageSize.rolls
  canopy := z.ready.canopy v r
  hall := z.roofZone v r
  top := Obj.Whole.le (z.home v r)
  table _ := rfl

abbrev upper := z.marquee .high .solo
abbrev lit := z.marquee .mid .big

lemma log_volume : hlog (hcard z.M.L) ≤ Slack 640000000 := by
  have p : (0:ℝˢ) < hcard z.M.L := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (Hy ℝ) := hnatCast (hcard (M z).L)
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Tropic.Step.one q5) q2) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.one q5) }) 1 q2 7 rfl rfl
                                       have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Tropic.Step.one q5) q2) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.one q5) }) 0
                                         (Tropic.Op.sub q5 (Tropic.Step.one q5) q2) 7 rfl rfl
                                       have q10 := @Iff.mp (1 ≤ q2) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Tropic.Step.one q5) q2)) (Tropic.Op.leSub q5 (Tropic.Step.one q5) q2) (@Settings.lge _)
                                       have q11 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q5) _ _ _ q9 q10
                                       have q13 := Tropic.Lin.ofZero _ _ true (Tropic.Step.one q5) _ (@Tropic.Lin.radd q5 _ _ _ q9 q2 _ q7 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q5 _ q2))
                                       have q15 := fun (q1 : ¬0 < q2) => have q6 := (fun (q3 : ¬Tropic.Good q5 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ q2) q3) :); have q8 := (Tropic.Lin.ofGood _ _ _
                                         (Tropic.Step.one q5) _ _ _ q7 (Classical.byContradiction q6) :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q8 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 0))) q11 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q12) 0 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                    (Tropic.Step.pos_one q5) :)
                                       exact Classical.byContradiction q15)
  rw [← hlog_Cloud]

  have h : (hcard z.M.L:ℝˢ) ≤ Cloud 640000000 := z.size.lanes
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : ℝ), (Nat.cast (Nat.card capture) ≤ x5) → (@LT.lt ℝ _ 0 (Nat.cast (Nat.card capture))) → Real.log (Nat.cast (Nat.card capture)) ≤ Real.log x5 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      let q7 := Cloud 640000000
      let q8 := (M z).L
      let q9 := hcard q8
      let q14 : (Hy ℝ) := hnatCast q9
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 (Playhouse.sound z.toPlayhouse).L q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q8 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q8) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i =>
        Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q14 _ (fun i =>
        Nat.cast (Nat.card (q2 i))) (@Transfer.Prog.models_empty q1) q13 :); have q43 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 q7 q4) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q4 q15 q5 :);
        have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q42 := (fun (q18 : Reidx q1) (q19 : ∀ (i : ShelfModel.Sample), Nat.cast (Nat.card (q2 (q18.run i))) ≤ q4 (q18.run i)) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℝ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _
        (fun i => Nat.card (q2 (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q18.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q18))) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q14 _ (fun i => Nat.cast (Nat.card
        (q2 (q18.run i)))) q20 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q41 := (fun (q25 : Reidx q18.stage) (q26 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (Nat.card (q2 (q18.run
        (q25.run i)))))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => q2 (q18.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx q1 _ _ _ q2 q3 q18) q25) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q8) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => Nat.card (q2 (q18.run
        (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q14 _
        (fun i => Nat.cast (Nat.card (q2 (q18.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q14) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ (hlog q14) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q18.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q18.run
        (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q5 q18) q25) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q7) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
        (hlog q7) _ (fun i => Real.log (q4 (q18.run (q25.run i)))) q33 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 _ _ (q19 (q25.run q38))
        (q26 q38) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeProof _ _ _ p _ q24 q41 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
      exact Transfer.doneClose _ _ q47); clear p h; intro capture capture h p)
  exact Real.log_le_log p h

lemma degree : hlog z.M.k.dg ≤ (notches:ℝˢ) * hlog 2 := by
  have h : StageSize.U.Mod (hlog z.M.k.dg) := z.size.log_dg
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (NF.dg (M z).k)
   let q3 : (Hy ℝ) := hnatCast notches
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := hlog 2
   let q6 := q3 * q5
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q10 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q8 q9 2) (Tropic.Op.oneRow q8)
   let q11 := Tropic.Op.inv q8 2
   let q12 := Slack 630000000
   let q13 := Tropic.Step.cost q8 (Scale.v StageSize.U)
   let q14 := Q 200000000
   let q15 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => 1 / 2) fun h => q11) (Tropic.fork q8 2 (fun h => Tropic.Op.sub q8 (1 / 2) q5) fun h => q5))
                                      (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Tropic.Op.sub q8 q3 q12) fun h => q12) (Tropic.fork q8 6 (fun h => q3) (Tropic.fork q8 7 (fun h => Tropic.Op.sub q8 q2 q6) fun h => q6))))
                                      (Tropic.fork q8 12 (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q2) fun h => q9) (Tropic.fork q8 11 (fun h => q13) fun h => Scale.v StageSize.U)) (Tropic.fork q8 14 (Tropic.fork q8 13 (fun h =>
     Q 509999999) fun h => Tropic.Step.cost q8 (Q 509999999)) (Tropic.fork q8 15 (fun h => q14) (Tropic.fork q8 16 (fun h => 2) fun h => Tropic.Op.sub q8 2 (Scale.v StageSize.U))))) }
   have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 0 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) _ _ q10
   have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q15 2 _ 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 0 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q8 (1 / 2) q5)
   have q18 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q20 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 509999999) q12 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   let q22 := Tropic.Step.zero q8
   have q24 := fun (q21 : Tropic.Good q8 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q22 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q14 true q21)
   have q25 := Tropic.Step.cmp_link q8 (Scale.v StageSize.U) q14 q9 (@And.right _ _ (@QS_cmp _)) q24
   let q27 := Tropic.Step.two q8
   have q28 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 4 _ 19 rfl rfl) q12 _ (Tropic.spot_intro q8 q15 5 q12 19 rfl rfl) q3 _
     (Tropic.spot_intro q8 q15 6 q3 19 rfl rfl) (@Tropic.Op.subRow q8 q3 q12)))
   have q30 := Tropic.spot_intro q8 q15 4 (Tropic.Op.sub q8 q3 q12) 19 rfl rfl
   have q31 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 q12) (@SlackN_cast _))
   have q34 := fun (q26 : ¬Tropic.Cmp q8 q27 q12 q3) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q15 6 q3 19 rfl rfl) q26 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 6))) q29 (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q30 q31) :);
     (Tropic.Lin.finish q8 q15 true q12 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q8 q15 5 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
        (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.spot (Nat.pow 19 4))))
        (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q8 q15 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q22 q12) (@And.left _ _ (@Slack_growth _))) :)
   have q37 := fun (q35 : Tropic.Good q8 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 q22 q12) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q8 q12 true q35)
   have q38 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37
   have q40 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
   have q42 := fun (q39 : Tropic.Good q8 false false q11) => Tropic.Op.scalePos _ _ _ _ q40 (Tropic.Step.of_zero _ _ true q39)
   let q45 := Tropic.Mag.join q8 (Q 509999999) q14
   have q48 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 7 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q8 q15 8 q6 19 rfl rfl) q2 _
     (Tropic.spot_intro q8 q15 9 q2 19 rfl rfl) (@Tropic.Op.subRow q8 q2 q6)))
   have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl)
   have q67 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q66)
   have q68 := Tropic.spot_intro q8 q15 12 (Scale.v StageSize.U) 19 rfl rfl
   have q70 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q66)
   have q73 := fun (q71 : Tropic.Good q8 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q71)
   have q77 := @Iff.mp _ (¬Tropic.Cmp q8 q27 q14 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q78 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 15))))) 19 rfl rfl
   have q80 := fun (q69 : Tropic.Cmp q8 q27 q13 q9) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 11 q13 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) q69 q73 (Tropic.Mag.rootMark q8 q27) :);
     have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q15 11 q13 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q70 _ q74) (@Tropic.checked q8 q15 _ 19 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q15 15 q14 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) (@And.right _ _ (@QS_cmp _)) q24 q75 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) _ _
     (Tropic.spot_intro q8 q15 15 q14 19 rfl rfl) q77 q25 _ q76 q78 :); (Tropic.Mag.finish _ _ q79 :)
   have q81 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q15 11 q13 19 rfl rfl) _ _ q68 (Tropic.Step.cost_ub _ _ q80) q73 (Tropic.Mag.twoMark q8 q45)
   have q83 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 16 2 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
   have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q15 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.rscale q8 q15 q11 _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) q9 _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) 2 1 q40)) 2) _
     (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 17 _ 19 rfl rfl) _ _ q68 _ _ (Tropic.spot_intro q8 q15 16 2 19 rfl rfl) (@Tropic.Op.subRow q8 _ _))
   have q85 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q83 _ q84)
   have q86 := Tropic.spot_intro q8 q15 17 (Tropic.Op.sub q8 2 (Scale.v StageSize.U)) 19 rfl rfl
   have q87 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 (Scale.v StageSize.U))) (Tropic.Op.leSub q8 2 (Scale.v StageSize.U)) (Scale.two_le (QS 200000000))
   have q90 := fun (q82 : ¬Tropic.Promo q8 true q11 (Scale.v StageSize.U)) => have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q68 q82) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q86 q87) :); (Tropic.Lin.finish q8 q15 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 19 10)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17)))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ q85 _ q88) 3 (@Tropic.checked q8 q15 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q40) :)
   have q91 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90)
   have q92 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q45)
   have q93 := Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q27 _ _ q91 q42) q92
   have q94 := Tropic.Mag.plus _ _ _ _ q67 _ (Tropic.Mag.plus _ _ _ _ q81 _ q93)
   have q95 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q15 11 q13 19 rfl rfl) _ q94 (@Tropic.checked q8 q15 _ 19 rfl rfl)
   have q103 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) 1))) 19 rfl rfl
   have q105 := fun (q99 : ¬Tropic.Cmp q8 q27 q9 q11) => have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) q99 :); have q101 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 1))) q100 2 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q15 _ q9 _ (@Tropic.Lin.rscale q8 q15 q11 _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) q9 _
     (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) 2 1 q40)) _ q101 :); (Tropic.Lin.finish q8 q15 true q9 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1))) (Tropic.Pack.times
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 2)) q102 0 q103 (Tropic.Step.pos_one q8) :)
   have q106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) (Classical.byContradiction q105) q25 (Tropic.Mag.twoMark q8 q45)
   have q109 := Tropic.spot_intro q8 q15 13 (Q 509999999) 19 rfl rfl
   have q110 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q45)
   have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q15 14 _ 19 rfl rfl) q110
   have q112 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 509999999 rfl
   have q113 := @Iff.mp _ (¬Tropic.Cmp q8 q14 (Q 509999999) q9) (@Iff.refl _) (Q_gap q112)
   have q114 := Tropic.Mag.weak _ _ _ q27 _ _ q109 _ _ (@Tropic.spot_intro q8 q15 14 _ 19 rfl rfl) (Tropic.Step.cost_lb q8 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q113) (Tropic.Mag.twoMark q8 q45)
   have q115 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q66) _ (Tropic.Mag.plus _ _ _ _ q111 _ q114)
   have q116 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))))) 19 rfl rfl
   have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) _ _ q109 q113 q25 _ q115 q116
   have q121 := Tropic.spot_intro q8 q15 2 (Tropic.Op.sub q8 (1 / 2) q5) 19 rfl rfl
   have q122 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (1 / 2) q5)) (Tropic.Op.leSub q8 (1 / 2) q5) (@And.left _ _ hlog_two)
   have q125 := fun (q1 : ¬q2 ≤ q6) => have q52 := (fun (q50 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q2 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q2 q6) (@Tropic.Step.sign_cover q8 _ q50)) :);
     have q53 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q8 q15 7 _ 19 rfl rfl) (Classical.byContradiction q52) :); have q119 := (fun (q19 : Tropic.Promo q8 true q11 q5) => have q43 := (Tropic.Step.cmp_link _ q27 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q19) q42 :); have q44 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q15 6 q3 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 8 q6 19 rfl rfl) rfl
     (Tropic.Step.prod_nz q8 q3 q5 q6 rfl q38 q43) :); have q46 := (Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q44) :); have q58 := (fun (q56 : ¬Tropic.Good q8 true false q5) => Tropic.Step.promo_sign _ _ _ _ q19
     (Tropic.Step.sign_cover _ _ q56) :); have q59 := (Tropic.Step.prod_sign q8 q3 q5 q6 rfl false false (trop_hnatCast (SlackN 630000000)) (Classical.byContradiction q58) :); have q61 := (fun (q55 : Tropic.Good q8 true true q6) =>
     Tropic.Step.prod_nz q8 q3 q5 q6 rfl q38 q43 (Tropic.Step.sign_zero _ _ q59 q55) :); have q63 := (fun (q47 : ¬Tropic.Promo q8 true q6 q2) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q15 9 q2 19 rfl rfl) q47 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q49 (Tropic.Pack.spot (Nat.pow 19 7)) q53 :); (Tropic.Lin.finish q8 q15 true q6 true
     (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q8 q15 8 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q54) 0 (@Tropic.checked q8 q15 _ 19 rfl rfl) q61 :) :);
     have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q65 := (Tropic.Step.cmp_link _ q27 _ _ q64 (Tropic.Step.prod_nz q8 q3 q5 q6 rfl q38 q43) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q15 9 q2 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) h q65 q95 :); have q97 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q15 _ _ (@Tropic.Mag.ofOne q8 q15 _
     (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q46 _ q96) :); have q98 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q8 q15 8 q6 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 9 q2 19 rfl rfl) q64
     (Tropic.Step.prod_nz q8 q3 q5 q6 rfl q38 q43) (Tropic.Mag.twoMark q8 q45) :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q15 q45 _ (@Tropic.Mag.weak q8 q15 q45 q27 q12 _ (Tropic.spot_intro q8 q15 5 q12 19 rfl rfl) q3 _
     (Tropic.spot_intro q8 q15 6 q3 19 rfl rfl) (Classical.byContradiction q34) q37 (Tropic.Mag.twoMark q8 q45)) _ (@Tropic.Mag.weak q8 q15 q45 q27 q11 _ (Tropic.spot_intro q8 q15 1 q11 19 rfl rfl) q5 _
     (Tropic.spot_intro q8 q15 3 q5 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q42 (Tropic.Mag.twoMark q8 q45))) _ (Tropic.Mag.plus _ _ _ _ q98 _ q106) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q15 10 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q15 5 q12 19 rfl rfl) q20 q25 _ (Tropic.Mag.plus _ _ _ _ q97 _ q107) (@Tropic.checked q8 q15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q108 q117) :) :); have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q15 3 q5 19 rfl rfl) q119 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q121 q122) :);
     (Tropic.Lin.finish q8 q15 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q123) 0 (@Tropic.checked q8 q15 _ 19 rfl rfl)
        (Tropic.Op.scalePos _ _ _ _ q40) :)
   exact Classical.byContradiction q125)

lemma depth_mod : (SlackS 630000000).Mod z.M.depth := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (Params.depth (M z).toParams)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q7 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q5 2) (Tropic.Op.oneRow q4)
   let q8 := hlog 2
   let q9 := q2 * q8
   let q10 := Slack 640000000
   let q11 : (Hy ℝ) := hnatCast notches
   let q12 := Slack 630000000
   let q13 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2) fun h => q5) (Tropic.fork q4 2 (fun h => 1 / 2) fun h => Tropic.Op.sub q4
                                      (1 / 2) q8)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => hlog (hnatCast (hcard (M z).L))) (Tropic.fork q4 6 (fun h => hlog (NF.dg (M z).k)) (Tropic.fork q4 7 (fun h => hlog (hnatCast
                                      (hcard (M z).L)) + hlog (NF.dg (M z).k)) fun h => Tropic.Op.sub q4 q9 (hlog (hnatCast (hcard (M z).L)) + hlog (NF.dg (M z).k)))))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q9)
     fun h => Tropic.Op.sub q4 (hlog (hnatCast (hcard (M z).L))) q10) (Tropic.fork q4 11 (fun h => q10) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 (hlog (NF.dg (M z).k)) (q11 * q8)) fun h => q11 * q8))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q2) fun h => Tropic.Step.cost q4 q10) (Tropic.fork q4 16 (fun h => q12) (Tropic.fork q4 17 (fun h => Tropic.Op.sub q4 q11 q12) fun h => q11)))) }
   have q14 := Tropic.spot_intro q4 q13 0 (Tropic.Op.inv q4 2) 19 rfl rfl
   have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q13 2 (1 / 2) 19 rfl rfl) _ _ q14 _ _ q7
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 2) _ (@Tropic.Lin.rzTimes q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 3 _ 19 rfl rfl) q8 _ (@Tropic.spot_intro q4 q13 4 q8 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q13 2 (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q4 _ q8)) 2)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) 2 1 (@Tropic.Op.scaleInv _ _ 0 1 (@Tropic.Op.castRow _ 2))) _ q16
   let q19 := Scale.v (SlackS 630000000)
   let q21 := Tropic.Step.two q4
   have q24 := Tropic.spot_intro q4 q13 3 (Tropic.Op.sub q4 (1 / 2) q8) 19 rfl rfl
   have q25 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) q8)) (Tropic.Op.leSub q4 (1 / 2) q8) (@And.left _ _ hlog_two)
   have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q24 q25) 2
   have q29 := fun (q20 : ¬Tropic.Cmp q4 q21 q5 q8) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 4 q8 19 rfl rfl) q20 :); have q23 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 4))) q22 2 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q17) _ (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) :);
     (Tropic.Lin.finish q4 q13 true q5 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q13 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 19 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2)))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2))) q27 0 (@Tropic.checked q4 q13 _ 19 rfl rfl)
        (Tropic.Step.pos_one q4) :)
   have q30 := @Nat.le_of_ble_eq_true (Nat.succ 630000000) 640000000 rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q4 q10 q12 q5) (@Iff.refl _) (Slack_gap q30)
   have q32 := Tropic.Step.cmp_link q4 q19 q12 q5 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q31)
   have q33 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 7 _ 19 rfl rfl) rfl) _
     (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 7 _ 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 9 q9 19 rfl rfl) (@Tropic.Op.subRow q4 q9 _))) _ (@Tropic.Lin.rzPlus q4 q13 _
     (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 10 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q4 q13 11 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 5 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q10)) _ (@Tropic.Lin.radd q4 q13 _ _
     (@Tropic.spot_intro q4 q13 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 13 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 6 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q43 := fun (q41 : Tropic.Good q4 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q10) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q10 true q41)
   have q44 := Tropic.spot_intro q4 q13 15 (Tropic.Step.cost q4 q10) 19 rfl rfl
   have q45 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q19 q10)
   have q46 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q4 q13 11 q10 19 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q4 q10) q43 q45
   have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q13 16 q12 19 rfl rfl) q31 q32 _ (@Tropic.Mag.weak q4 q13 _ q19 q12 _ (Tropic.spot_intro q4 q13 16 q12 19 rfl rfl) q5 _
     (Tropic.spot_intro q4 q13 1 q5 19 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.leftMark q4 _ q19 q10 (@Tropic.Mag.rootMark q4 _))) (@Tropic.checked q4 q13 _ 19 rfl rfl)
   have q53 := Tropic.spot_intro q4 q13 8 (Tropic.Op.sub q4 q9 (hlog (hnatCast (hcard (M z).L)) + hlog (NF.dg (M z).k))) 19 rfl rfl
   have q54 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q9 (hlog (hnatCast (hcard (M z).L)) + hlog (NF.dg (M z).k)))) (@Tropic.Op.leSub q4 q9 _) (@Params.depth_bound _)
   have q57 := Tropic.spot_intro q4 q13 13 (q11 * q8) 19 rfl rfl
   have q61 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 17 _ 19 rfl rfl) q12 _ (Tropic.spot_intro q4 q13 16 q12 19 rfl rfl) q11 _
     (Tropic.spot_intro q4 q13 18 q11 19 rfl rfl) (@Tropic.Op.subRow q4 q11 q12)))
   have q63 := Tropic.spot_intro q4 q13 17 (Tropic.Op.sub q4 q11 q12) 19 rfl rfl
   have q64 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q12) (@SlackN_cast _))
   have q67 := fun (q60 : ¬Tropic.Cmp q4 q21 q12 q11) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 18 q11 19 rfl rfl) q60 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 18))) q62 (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q63 q64) :);
     (Tropic.Lin.finish q4 q13 true q12 true (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.spot_intro q4 q13 16 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17))
        (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Pack.spot (Nat.pow 19 17))))
        (Tropic.Lin.plus _ _ _ _ _ q61 _ q65) 0 (@Tropic.checked q4 q13 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q12) (@And.left _ _ (@Slack_growth _))) :)
   have q68 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q31)
   have q69 := Tropic.Step.prod_nz q4 q11 q8 (q11 * q8) rfl q68 q33
   have q70 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q13 18 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q8 19 rfl rfl) _ _ q57 rfl q69
   have q71 := Tropic.Mag.ofUnit _ _ q19 _ q70
   have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 16 q12 19 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 19 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q4 q19)
   have q77 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q11 q12) (@SlackN_cast _))
   have q83 := fun (q80 : Tropic.Good q4 true true q11) => have q81 := (Tropic.Step.sign_zero q4 q11 (trop_hnatCast (SlackN 630000000)) q80 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q31) q81 :)
   have q85 := fun (q75 : ¬Tropic.Cmp q4 q21 q11 q12) => have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 16 q12 19 rfl rfl) q75 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 16))) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q63 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q11 _
     (@Tropic.Lin.radd q4 q13 _ _ q63 q12 _ (Tropic.spot_intro q4 q13 16 q12 19 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 18 q11 19 rfl rfl) (@Tropic.Op.subRow q4 q11 q12))) _ q78 :);
     (Tropic.Lin.finish q4 q13 true q11 true (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.spot_intro q4 q13 18 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot
        (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))))) q79 0
        (@Tropic.checked q4 q13 _ 19 rfl rfl) q83 :)
   have q86 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 18 q11 19 rfl rfl) _ _ (Tropic.spot_intro q4 q13 16 q12 19 rfl rfl) (Classical.byContradiction q85) q68 (Tropic.Mag.twoMark q4 q19)
   have q91 := Tropic.spot_intro q4 q13 12 (Tropic.Op.sub q4 (hlog (NF.dg (M z).k)) (q11 * q8)) 19 rfl rfl
   have q92 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hlog (NF.dg (M z).k)) (q11 * q8))) (@Tropic.Op.leSub q4 _ _) (degree z)
   have q94 := Tropic.spot_intro q4 q13 10 (Tropic.Op.sub q4 (hlog (hnatCast (hcard (M z).L))) q10) 19 rfl rfl
   have q95 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hlog (hnatCast (hcard (M z).L))) q10)) (@Tropic.Op.leSub q4 _ q10) (log_volume z)
   have q106 := fun (q1 : ¬Scale.Mod (SlackS 630000000) q2) => have q38 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q19 q10) _ (@Tropic.Mag.negUnit q4 q13 _ (@Tropic.Mag.ofMul q4 q13 q2 _ (Tropic.spot_intro q4 q13 14 q2 19 rfl rfl) q8 _
     (Tropic.spot_intro q4 q13 4 q8 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 9 q9 19 rfl rfl) rfl (@Tropic.Step.prod_nz q4 q2 q8 q9 rfl (Tropic.Step.cmp_z q4 q19 q2 q5 q1) q33))) :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _
     (@Tropic.Mag.marked q4 q13 _ q10 _ (@Tropic.spot_intro q4 q13 15 _ 19 rfl rfl) (@Tropic.Mag.rightMark q4 _ q19 q10 (@Tropic.Mag.rootMark q4 _))) :); have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q13 _ _
     (@Tropic.Mag.ofUnit q4 q13 _ _ (@Tropic.Mag.ofOne q4 q13 _ (Tropic.spot_intro q4 q13 1 q5 19 rfl rfl))) 2) _ q39 :); have q51 := (fun (q37 : Tropic.Cmp q4 q21 q9 q10) => have q47 := (Tropic.Mag.plus _ _ _ _ q46 _
     (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q21 q5 _ (Tropic.spot_intro q4 q13 1 q5 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 4 q8 19 rfl rfl) (Classical.byContradiction q29) q32 q45) _ (@Tropic.Mag.weak q4 q13 _ q21 q9 _
     (Tropic.spot_intro q4 q13 9 q9 19 rfl rfl) q10 _ (Tropic.spot_intro q4 q13 11 q10 19 rfl rfl) q37 (@Tropic.Step.prod_nz q4 q2 q8 q9 rfl (Tropic.Step.cmp_z q4 q19 q2 q5 q1) q33) q45)) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q13 14 q2 19 rfl rfl) q1 q32 _ (Tropic.Mag.plus _ _ _ _ q40 _ q47) (@Tropic.checked q4 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q48 q49) :) :); have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 11 q10 19 rfl rfl) q51 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q53 q54) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q36) _ q55 :);
     have q59 := (Tropic.Mag.ofUnit _ _ q19 _ (@Tropic.Mag.negUnit q4 q13 _ (@Tropic.Mag.ofMul q4 q13 q2 _ (Tropic.spot_intro q4 q13 14 q2 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 4 q8 19 rfl rfl) q9 _
     (Tropic.spot_intro q4 q13 9 q9 19 rfl rfl) rfl (@Tropic.Step.prod_nz q4 q2 q8 q9 rfl (Tropic.Step.cmp_z q4 q19 q2 q5 q1) q33))) :); have q73 := (Tropic.Step.prod_nz q4 q2 q8 q9 rfl (Tropic.Step.cmp_z q4 q19 q2 q5 q1) q33 :);
     have q90 := (fun (q58 : Tropic.Cmp q4 q21 q9 (q11 * q8)) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 q9 19 rfl rfl) _ _ q57 q58 q73 (Tropic.Mag.twoMark q4 q19) :); have q87 := (Tropic.Mag.plus _ _ _ _ q72 _
     (Tropic.Mag.plus _ _ _ _ q74 _ q86) :); have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q71) _ q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q13 14 q2 19 rfl rfl) q1 q32 _ q88 (@Tropic.checked q4 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q57 q90) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q91 q92) :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q94 q95) _ q93 :); have q98 := (fun (q35 : ¬Tropic.Good q4 true true q9) => Tropic.Lin.finish q4 q13 true q9 true (Tropic.Pack.spot (Nat.pow 19 9))
     (Tropic.spot_intro q4 q13 9 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12))
     (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))))
     (Tropic.Lin.plus _ _ _ _ _ q56 _ q96) 0 (@Tropic.checked q4 q13 _ 19 rfl rfl) q35 :); have q101 := (fun (q18 : Tropic.Good q4 true false q8) => have q34 := (Tropic.Step.prod_sign q4 q2 q8 q9 rfl false false (@trop_hnatCast _) q18 :);
     have q99 := (Tropic.Step.sign_zero _ _ q34 (Classical.byContradiction q98) :); (Tropic.Step.prod_nz q4 q2 q8 q9 rfl (Tropic.Step.cmp_z q4 q19 q2 q5 q1) q33 q99 :) :); have q102 := (Tropic.Lin.ofGood _ _ true q5 true _ _
     (Tropic.spot_intro q4 q13 4 q8 19 rfl rfl) (Tropic.Step.sign_cover _ _ q101) :); have q103 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q102 2 :); have q104 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q5 _ q17) _ (Tropic.Lin.plus _ _ _ _ _ q103 _ q26) :); (Tropic.Lin.finish q4 q13 true q5 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1)))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                           (Tropic.Pack.spot (Nat.pow 19 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                                           (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2))) q104 0 (@Tropic.checked q4 q13 _ 19 rfl rfl)
                                                                                           (Tropic.Step.pos_one q4) :)
   exact Classical.byContradiction q106)

lemma slot_bound : z.M.slotCap < z.M.bar := by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := (M z).toParams
                                                let q3 := Params.slotCap q2
                                                let q4 := q2.toSettings
                                                let q5 := q4.bar
                                                have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                let q9 := Tropic.Step.one q8
                                                have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 17) q9) (@Iff.refl _) q6
                                                have q11 := Tropic.Step.cmp_link q8 (Scale.v (EjS 17)) (Ej 17) q9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                let q12 := Params.floorWide q2
                                                have q13 := Tropic.spot_intro q8 ({ base := 9, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                      fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q12) fun h => Tropic.Step.cost q8 q12) (Tropic.fork q8 6 (fun h => Scale.v (Params.d q2))
                                                  (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => Tropic.Op.sub q8 q5 q3))) }) 2 (Tropic.Step.cost q8 q3) 9 rfl rfl
                                                have q14 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v (Params.d q2)) q3) q12)
                                                have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q13 q15)
                                                let q17 := Scale.v q4.u
                                                have q18 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q3 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                let q19 := Tropic.Step.two q8
                                                have q20 := Tropic.spot_intro q8 ({ base := 9, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                      fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q12) fun h => Tropic.Step.cost q8 q12) (Tropic.fork q8 6 (fun h => Scale.v (Params.d q2))
                                                  (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => Tropic.Op.sub q8 q5 q3))) }) 3 q3 9 rfl rfl
                                                have q21 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v (Params.d q2)) q3) q12)
                                                have q22 := Tropic.Mag.weak _ _ _ q19 _ _ q20 _ _ q13 (Tropic.Step.cost_lb q8 q3) (Tropic.Step.cmp_z _ _ _ _ q18) q21
                                                have q28 := Tropic.spot_intro q8 ({ base := 9, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                      fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q12) fun h => Tropic.Step.cost q8 q12) (Tropic.fork q8 6 (fun h => Scale.v (Params.d q2))
                                                  (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => Tropic.Op.sub q8 q5 q3))) }) 8 (Tropic.Op.sub q8 q5 q3) 9 rfl rfl
                                                have q31 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q4)))
                                                have q32 := @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q5) q31
                                                have q36 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.d q2)) q5 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                have q40 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q12 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                have q41 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q12 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                have q42 := Tropic.spot_intro q8 ({ base := 9, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                      fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q12) fun h => Tropic.Step.cost q8 q12) (Tropic.fork q8 6 (fun h => Scale.v (Params.d q2))
                                                  (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => Tropic.Op.sub q8 q5 q3))) }) 4 q12 9 rfl rfl
                                                have q43 := Tropic.spot_intro q8 ({ base := 9, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                      fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q12) fun h => Tropic.Step.cost q8 q12) (Tropic.fork q8 6 (fun h => Scale.v (Params.d q2))
                                                  (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => Tropic.Op.sub q8 q5 q3))) }) 5 (Tropic.Step.cost q8 q12) 9 rfl rfl
                                                have q44 := Tropic.Mag.weak _ _ _ q19 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q8 q12) (Tropic.Step.cmp_z _ _ _ _ q41) q21
                                                have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q12 _ (@Tropic.spot_intro q8 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q12 q14)) _ q44
                                                have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 9 rfl rfl))) _ q45
                                                have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q9 9 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 4 q12 9 rfl rfl) q40 q11 _ q46 (@Tropic.checked q8 _ _ 9 rfl rfl)
                                                have q48 := @Iff.mp _ (¬Tropic.Cmp q8 q12 (Scale.v (Params.d q2)) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                have q49 := @Iff.mp _ (¬Tropic.Cmp q8 q17 (Scale.v (Params.d q2)) q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                have q50 := Tropic.spot_intro q8 ({ base := 9, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                      fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q12) fun h => Tropic.Step.cost q8 q12) (Tropic.fork q8 6 (fun h => Scale.v (Params.d q2))
                                                  (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => Tropic.Op.sub q8 q5 q3))) }) 6 (Scale.v (Params.d q2)) 9 rfl rfl
                                                have q51 := Tropic.spot_intro q8 ({ base := 9, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3)
                                                                                      fun h => q3)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q12) fun h => Tropic.Step.cost q8 q12) (Tropic.fork q8 6 (fun h => Scale.v (Params.d q2))
                                                  (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2))) fun h => Tropic.Op.sub q8 q5 q3))) }) 7 (Tropic.Step.cost q8 (Scale.v (Params.d q2))) 9 rfl rfl
                                                have q52 := Tropic.Mag.weak _ _ _ q19 _ _ q50 _ _ q51 (Tropic.Step.cost_lb q8 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q49) q21
                                                have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 7 _ 9 rfl rfl) (@Tropic.Mag.leftMark q8 _ _ q3 (Tropic.Mag.leftMark _ _ _ _ q14))) _ q52
                                                have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 9 rfl rfl))) _ q53
                                                have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q9 9 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 6 _ 9 rfl rfl) q48 q11 _ q54 (@Tropic.checked q8 _ _ 9 rfl rfl)
                                                have q57 := fun (q1 : ¬q3 < q5) => have q26 := (fun (q24 : ¬Tropic.Op.le q8 q5 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 q3 q5) q24) :); have q27 := (@Iff.mp _ (Tropic.Good q8 true true
                                                  (Tropic.Op.sub q8 q5 q3)) (Tropic.Op.leSub q8 q5 q3) (Classical.byContradiction q26) :); have q34 := (fun (q23 : ¬Tropic.Promo q8 true q5 q3) => have q29 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (@Tropic.Lin.ofNotPromo q8 _ q5 _ q3 _ q20 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8)))
                                                  (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q28 q27) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q5 _ (@Tropic.Lin.radd q8 _ _ _
                                                  (@Tropic.spot_intro q8 _ 8 _ 9 rfl rfl) q3 _ q20 q5 _ (@Tropic.spot_intro q8 _ 1 q5 9 rfl rfl) (@Tropic.Op.subRow q8 q5 q3))) _ q29 :); (Tropic.Lin.finish q8
                                                  ({ base := 9, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q3) fun h => q3)) (Tropic.fork q8 5
                                                  (Tropic.fork q8 4 (fun h => q12) fun h => Tropic.Step.cost q8 q12) (Tropic.fork q8 6 (fun h => Scale.v (Params.d q2)) (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v (Params.d q2)))
                                                  fun h => Tropic.Op.sub q8 q5 q3))) }) true q5 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q8 _ 1 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q30 0 (@Tropic.checked q8 _ _ 9 rfl rfl) q32 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34) :);
                                                  have q37 := (Tropic.Mag.weak _ _ _ q19 _ _ (@Tropic.spot_intro q8 _ 1 q5 9 rfl rfl) _ _ q20 q35 (Tropic.Step.cmp_z _ _ _ _ q36) q21 :); have q38 := (Tropic.Mag.plus _ _ _ _ q16 _
                                                  (Tropic.Mag.plus _ _ _ _ q22 _ q37) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q5 9 rfl rfl) (@Iff.mp _ _
                                                  (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q11 _ q38 (@Tropic.checked q8 _ _ 9 rfl rfl) :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q47) q55 :);
                                                  (Tropic.Mag.finish _ _ q56 :)
                                                exact Classical.byContradiction q57)

lemma ports_mod : (EjS 14).Mod z.M.ports := by
  have b : z.M.bar = StageSize.R.v := z.size.bar
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (M z).toParams
   let q3 : (Hy ℝ) := hnatCast (Params.ports q2)
   have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 17 rfl)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 14) (Ej 17) q7) (@Iff.refl _) q4
   have q9 := Tropic.Step.cmp_link q6 (Scale.v (EjS 17)) (Ej 17) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q10 := Params.loft q2
   have q11 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.basic q2)) q10 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps q2)))
   let q12 := Scale.v (Params.bigger q2)
   let q13 := q2.bar
   let q14 := Q 510000000
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q10 ^ 2) fun h =>
                                      Tropic.Step.cost q6 q10))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q12) fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 7 (fun h => q13) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6
                                      (Scale.v StageSize.R)) fun h => Scale.v StageSize.R)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Scale.v q2.h) fun h => q14) (Tropic.fork q6 12 (fun h => Ej 14)
     (Tropic.fork q6 13 (fun h => 2) fun h => q10 ^ 2 + 1))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q10 ^ 2 + 1 + 2) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 q3 (q10 ^ 2 + 1 + 2)) fun h => Tropic.Op.sub q6 q13
     (Scale.v StageSize.R))) (Tropic.fork q6 18 (fun h => Tropic.Op.sub q6 (Ej 0) (Ej 14)) (Tropic.fork q6 19 (fun h => Ej 0) fun h => Tropic.Op.sub q6 (Ej 0) q14)))) }
   have q17 := Tropic.spot_intro q6 q16 3 (q10 ^ 2 :) 19 rfl rfl
   have q18 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q16 2 q10 19 rfl rfl) _ _ q17 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q10 ^ 2 :)) (Tropic.Step.cmp_z _ _ _ _ q11)
   have q19 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (EjS 14)) q10) q12) (Scale.v StageSize.R)) (Q 400000000)) _ q18
   have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 19 rfl rfl))) _ q19
   have q21 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (EjS 14)) q10) q12) (Scale.v StageSize.R)) (Q 400000000))
   have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
   have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
   have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q16 4 _ 19 rfl rfl) q23
   let q26 := Tropic.Step.two q6
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.rscale q6 q16 _ _ (@Tropic.spot_intro q6 q16 13 _ 19 rfl rfl) q7 _ (@Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _
     (@Tropic.Lin.radd q6 q16 _ _ q17 q7 _ (@Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 14 _ 19 rfl rfl) rfl)
   have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 14 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 13 _ 19 rfl rfl) _ _
     (@Tropic.spot_intro q6 q16 15 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 16 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 15 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q6 q16 1 q3 19 rfl rfl)
     (@Tropic.Op.subRow q6 q3 _)))
   have q35 := Tropic.spot_intro q6 q16 16 (Tropic.Op.sub q6 q3 (q10 ^ 2 + 1 + 2) :) 19 rfl rfl
   have q36 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (q10 ^ 2 + 1 + 2)) :) (@Tropic.Op.leSub q6 q3 _) (@And.right _ _ (@Params.ports_bounds q2))
   have q44 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (EjS 14)) q10) q12) (Scale.v StageSize.R)) (Q 400000000))
   have q48 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 1)))))))) 19 rfl rfl
   have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q12 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps q2)))
   have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.basic q2)) q12 q7) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger q2))
   have q52 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q16 5 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 6 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q51) q44
   have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q16 _ q12 _ (@Tropic.spot_intro q6 q16 6 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q12 q22)) _ q52
   have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl))) _ q53
   have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q12 19 rfl rfl) q50 q9 _ q54 (@Tropic.checked q6 q16 _ 19 rfl rfl)
   have q56 := Tropic.spot_intro q6 q16 9 (Scale.v StageSize.R) 19 rfl rfl
   have q57 := Tropic.spot_intro q6 q16 8 (Tropic.Step.cost q6 (Scale.v StageSize.R)) 19 rfl rfl
   have q59 := Tropic.spot_intro q6 q16 17 (Tropic.Op.sub q6 q13 (Scale.v StageSize.R)) 19 rfl rfl
   have q60 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q13 _) b)
   have q63 := And.right (And.right (Settings.gaps q2.toSettings))
   have q64 := @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q13) (And.left q63)
   have q66 := fun (q58 : ¬Tropic.Promo q6 true q13 (Scale.v StageSize.R)) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q56 q58) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q59 q60) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q13 _ (@Tropic.Lin.radd q6 q16 _ _
     (@Tropic.spot_intro q6 q16 17 _ 19 rfl rfl) _ _ q56 q13 _ (Tropic.spot_intro q6 q16 7 q13 19 rfl rfl) (@Tropic.Op.subRow q6 q13 _))) _ q61 :);
     (Tropic.Lin.finish q6 q16 true q13 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q6 q16 7 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot
        (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))))) q62 0
        (@Tropic.checked q6 q16 _ 19 rfl rfl) q64 :)
   have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
   have q68 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q13 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   have q69 := Tropic.Step.cmp_link _ q26 _ _ q67 (Tropic.Step.cmp_z _ _ _ _ q68)
   have q70 := Tropic.Mag.weak _ _ _ q26 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q6 (Scale.v StageSize.R)) q69 q44
   have q71 := Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.weak q6 q16 _ q26 q13 _ (Tropic.spot_intro q6 q16 7 q13 19 rfl rfl) _ _ q56 q67 (Tropic.Step.cmp_z _ _ _ _ q68) q44)
   have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl))) _ (@Tropic.Mag.marked q6 q16 _ _ _
     (@Tropic.spot_intro q6 q16 8 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)))) _ q71
   have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 7 q13 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))) q9 _ q72
     (@Tropic.checked q6 q16 _ 19 rfl rfl)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v StageSize.R) (Scale.v q2.h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q76 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 10 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q75) (@Tropic.Mag.rightMark q6 _ _ _ q21)
   have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 10 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q9 _ q76
     (@Tropic.checked q6 q16 _ 19 rfl rfl)
   have q78 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q79 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 14) q7) (@Iff.refl _) q78
   have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 12 (Ej 14) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.leftMark q6 _ _ q10
     (Tropic.Mag.leftMark _ _ _ _ q22))
   have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 18 _ 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 12 (Ej 14) 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 19 _ 19 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 20 _ 19 rfl rfl) q14 _ (Tropic.spot_intro q6 q16 11 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 19 _ 19 rfl rfl)
     (@Tropic.Op.subRow q6 _ q14)))
   have q85 := Tropic.spot_intro q6 q16 18 (Tropic.Op.sub q6 (Ej 0) (Ej 14)) 19 rfl rfl
   have q86 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) (Ej 14))) (Tropic.Op.leSub q6 (Ej 0) (Ej 14)) (@And.left _ _ (@Ej_trigger _))
   have q87 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q14)) (Tropic.Op.eqSub q6 (Ej 0) q14) (And.left (And.right (Ej_trigger 17)))
   have q88 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q16 20 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q87)
   have q89 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q85 q86) (Tropic.Pack.spot (Nat.pow 19 20)) q88
   have q91 := fun (q81 : ¬Tropic.Promo q6 true q14 (Ej 14)) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 12 (Ej 14) 19 rfl rfl) q81 :); have q84 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q14 _ q82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q83 :);
     (Tropic.Lin.finish q6 q16 true q14 true (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.spot_intro q6 q16 11 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.spot (Nat.pow 19 11)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 19)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))) (Tropic.Pack.spot (Nat.pow 19 20))))
        (Tropic.Lin.plus _ _ _ _ _ q84 _ q89) 0 (@Tropic.checked q6 q16 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ (@Q_large _))) :)
   have q92 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
   have q93 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q94 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q14 q7) (@Iff.refl _) (Q_gap q93)
   have q95 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q16 11 q14 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 12 (Ej 14) 19 rfl rfl) q92 (Tropic.Step.cmp_z _ _ _ _ q94) q44
   have q96 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) 19 rfl rfl
   have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q16 11 q14 19 rfl rfl) q94 q9 _ (Tropic.Mag.plus _ _ _ _ q80 _ q95) q96
   have q99 := fun (q1 : ¬Scale.Mod (EjS 14) q3) => have q31 := (fun (q29 : Tropic.Cmp q6 q26 q3 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q16 _ _ q7 _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) q3 _
     (Tropic.spot_intro q6 q16 1 q3 19 rfl rfl) q1 q9 _ (@Tropic.Mag.weak q6 q16 _ q26 q3 _ (Tropic.spot_intro q6 q16 1 q3 19 rfl rfl) q7 _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) q29 (@Tropic.Step.cmp_z q6 _ q3 q7 q1)
     (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 q16 _ 19 rfl rfl)) :); have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) q31 :); have q33 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 0))) q32 3 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q28) _ q33 :); have q41 := (fun (q38 : Tropic.Good q6 true true q3) => have q39 := (Tropic.Step.sign_zero q6 q3
     (@trop_hnatCast _) q38 :); (Tropic.Step.cmp_z q6 (Scale.v (EjS 14)) q3 q7 q1 q39 :) :); have q43 := (fun (q25 : (¬Tropic.Cmp q6 q26 q3 (q10 ^ 2) :)) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q35 q36) :); (Tropic.Lin.finish q6 q16 true q3 true (Tropic.Pack.spot
     (Nat.pow 19 1)) (Tropic.spot_intro q6 q16 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 13)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 3)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 0 (@Tropic.checked q6 q16 _ 19 rfl rfl) q41 :) :);
     have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q3 19 rfl rfl) _ _ q17 (Classical.byContradiction q43) (Tropic.Step.cmp_z q6 (Scale.v (EjS 14)) q3 q7 q1) q44 :); have q46 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ _ q10 _ (Tropic.spot_intro q6 q16 2 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 4 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q11)
     (@Tropic.Mag.twoMark q6 _)) 2) _ q45 :); have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q24 2) _ q46 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q7 19 rfl rfl) _ _
     (Tropic.spot_intro q6 q16 1 q3 19 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q20 _ q47) q48 :); have q74 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q55) q73 :); have q98 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q74 q77) q97 :); (Tropic.Mag.finish _ _ q98 :)
   exact Classical.byContradiction q99)

private lemma pocket : (SlackS 630000000).Pocket := by
  have m : logHorizonCore ≤ hlog horizonH := by
    have p : 0 < horizonH := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := fun (q1 : ¬0 < horizonH) => q1 (And.left horizon_inf)
                                 exact Classical.byContradiction q2)
    have h := horizonH_bounds.1
    (suffices q0 : ∀ (capture capture_1 : ℝ), Real.exp capture ≤ capture_1 → 0 < capture_1 → capture ≤ Real.log capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 logHorizonCore q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 logHorizonCore) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp logHorizonCore) _ (fun i =>
          Real.exp (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q28 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 horizonH q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ horizonH _ q4 q8 q5 :);
          have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q27 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Real.exp (q2 (q11.run i)) ≤ q4 (q11.run i)) => have q13 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ 0) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ horizonH _ (fun i => q4 (q11.run i)) q13
          (Rep.reidx q5 q11) :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q26 := (fun (q16 : Reidx q11.stage) (q17 : ∀ (i : ShelfModel.Sample), 0 < q4 (q11.run (q16.run i))) =>
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ logHorizonCore _ (fun i => q2 (q11.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q11) q16) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ horizonH _ (fun i => q4 (q11.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q11) q16) :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 horizonH) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog horizonH) _ (fun i => Real.log (q4 (q11.run (q16.run i)))) q18 q20 :);
          have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 _ _ (q12 (q16.run q23)) (q17 q23) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q22 q24) :) :);
          (Transfer.dischargeProof _ _ _ p _ q15 q26 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :)
        exact Transfer.doneClose _ _ q32); clear p h; intro capture capture h p)
    simpa using Real.log_le_log (Real.exp_pos _) h
  constructor
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v (SlackS 630000000)
   have q3 := of_decide_eq_true (@id (decide (0 < 630000000) = true) rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 630000000
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 logHorizonCore q7) (@Iff.refl _) (Slack_horizon_gap q3)
   let q10 := Tropic.Step.zero q5
   have q12 := fun (q9 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q9)
   have q13 := Tropic.Step.cmp_link q5 q2 q6 q7 (@And.right _ _ (@SlackS_cmp _)) q12
   let q17 := Tropic.Step.cost q5 q2
   have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q19 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q7) (Tropic.fork q5 2 (fun h => q2) fun h => logHorizonCore)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
     hlog horizonH) fun h => Tropic.Op.sub q5 logHorizonCore (hlog horizonH)) (Tropic.fork q5 6 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2)) }
   have q20 := Tropic.spot_intro q5 q19 4 (hlog horizonH) 11 rfl rfl
   have q21 := Tropic.spot_intro q5 q19 5 (Tropic.Op.sub q5 logHorizonCore (hlog horizonH)) 11 rfl rfl
   have q22 := Tropic.Op.leSub q5 logHorizonCore (hlog horizonH)
   have q23 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 logHorizonCore (hlog horizonH))) q22 m
   have q24 := Tropic.Lin.ofGood _ _ _ logHorizonCore _ _ _ q21 q23
   have q28 := fun (q16 : ¬Tropic.Promo q5 true logHorizonCore (hlog horizonH)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q16) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q25 :); (Tropic.Lin.finish q5 q19 true logHorizonCore true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q26 0
                                                                                        (@Tropic.checked q5 q19 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q10 _) logHorizonCore_pos) :)
   have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
   have q32 := fun (q30 : Tropic.Good q5 false false logHorizonCore) => @Iff.mp (0 < logHorizonCore) (¬Tropic.Good q5 true true logHorizonCore) (Tropic.Op.ltNot q5 q10 logHorizonCore) logHorizonCore_pos
     (Tropic.Step.of_zero q5 logHorizonCore true q30)
   let q33 := Tropic.Step.two q5
   have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 1 q7 11 rfl rfl)
   have q35 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q34)
   have q37 := Tropic.spot_intro q5 q19 3 logHorizonCore 11 rfl rfl
   have q40 := fun (q38 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
   have q44 := Tropic.Mag.weak _ _ _ q33 _ _ q37 _ _ q20 q29 q32 (Tropic.Mag.twoMark q5 q6)
   have q49 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.rscale q5 q19 _ _ (@Tropic.spot_intro q5 q19 6 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q19 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
     (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 7 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 2 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 6 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
   have q51 := Tropic.spot_intro q5 q19 7 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
   have q52 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (SlackS 630000000))
   have q55 := fun (q48 : ¬Tropic.Promo q5 true q7 q2) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q2 11 rfl rfl) q48 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q51 q52) :);
     (Tropic.Lin.finish q5 q19 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q19 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q53) 1 (@Tropic.checked q5 q19 _ 11 rfl rfl)
        (Tropic.Step.pos_one q5) :)
   have q56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55)
   have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q7 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q33 _ _ q56 q13) (Tropic.Mag.rootMark q5 q6)
   have q62 := fun (q1 : ¬Much q2 1 (hlog horizonH)) => have q15 := (fun (q14 : ¬Tropic.Cmp q5 q2 (hlog horizonH) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q46 := (fun (q36 : Tropic.Cmp q5 q33 q17 q7) =>
     have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q17 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q7 11 rfl rfl) q36 q40 (Tropic.Mag.twoMark q5 q6) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q19 0 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q41) (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q19 1 q7 11 rfl rfl)
     (Classical.byContradiction q15) (Tropic.Step.cmp_link _ q33 _ _ q29 q32) q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q7 11 rfl rfl) _ _ q37 q8 q13 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44)
     (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q19 0 q17 11 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q2 11 rfl rfl)
     (Tropic.Step.cost_ub _ _ q46) q40 (Tropic.Mag.twoMark q5 q6) :); have q58 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q47 _ q57) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q19 0 q17 11 rfl rfl) _ q58 (@Tropic.checked q5 q19 _ 11 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q19 1 q7 11 rfl rfl) (Classical.byContradiction q15)
     (Tropic.Step.cmp_link _ q33 _ _ q29 q32) q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q8 q13 _ (Tropic.Mag.plus _ _ _ _ q60 _ q44)
     (@Tropic.checked q5 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
   exact Classical.byContradiction q62)

/-- Cross-view reusable Galois numbering. -/
def ribbon : z.M.Ribbon := (z.M.windup z.degree).choose

lemma rig : z.lit.Rig z.ribbon notches rowCount := by
  have := pocket
  have g : (SlackS 630000000) ≤ z.M.G := by change _ ≤ EjS 17; (set_option backward.isDefEq.respectTransparency false in
                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                let q5 := Slack 630000000
                                                                have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                  (@Slack_growth _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                have q8 := Tropic.Step.cmp_link q4 (Scale.v (SlackS 630000000)) q5 (Tropic.Step.one q4) (@And.right _ _ (@SlackS_cmp _)) q7
                                                                let q9 := Slack 0
                                                                let q10 := Q 510000000
                                                                have q11 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 0 (Tropic.Step.one q4) 15 rfl rfl
                                                                have q12 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 1 (Scale.v
                                                                  (SlackS 630000000)) 15 rfl rfl
                                                                have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (EjS 17)) q5)
                                                                have q16 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                   (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                                                                have q18 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                                                have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 17) (Tropic.Step.one q4)) (@Iff.refl _) q18
                                                                have q20 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ q11 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q19)
                                                                  (@Tropic.Mag.leftMark q4 _ _ q5 q14)
                                                                have q22 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 6 (Tropic.Op.sub q4
                                                                  (Ej 0) q10) 15 rfl rfl
                                                                have q23 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 7 q10 15 rfl rfl
                                                                have q24 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 5 (Ej 0) 15 rfl rfl
                                                                have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 (Tropic.Op.subRow q4 (Ej 0) q10)
                                                                have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 15 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q4 _ 2 q9 15 rfl rfl) (Tropic.Op.subRow q4 q9 q10)
                                                                have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                                                                have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q27
                                                                have q29 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 3 (Ej 17) 15 rfl rfl
                                                                have q31 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 4 (Tropic.Op.sub q4 (Ej 0)
                                                                  (Ej 17)) 15 rfl rfl
                                                                have q32 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 17))) (Tropic.Op.leSub q4 (Ej 0) (Ej 17)) (@And.left _ _ (@Ej_trigger _))
                                                                have q33 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q10)) (Tropic.Op.eqSub q4 (Ej 0) q10) (And.left (And.right (Ej_trigger 0)))
                                                                have q34 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 (Tropic.Step.of_zero _ _ false q33)
                                                                have q35 := And.right (And.right (And.right (Slack_growth 0)))
                                                                have q36 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q9 q10)) (Tropic.Op.eqSub q4 q9 q10) q35
                                                                have q37 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 8 (Tropic.Op.sub q4 q9 q10) 15 rfl rfl
                                                                have q38 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 (Tropic.Step.of_zero _ _ true q36)
                                                                have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q38
                                                                have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q31 q32) _ q39
                                                                have q42 := fun (q21 : ¬Tropic.Promo q4 true q9 (Ej 17)) => have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 15 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q21) :);
                                                                  (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                             (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h => Ej 0)
                                                                     (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) true q9 true (Tropic.Pack.spot
                                                                     (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q40) 0 (@Tropic.checked q4 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9)
                                                                  (@And.left _ _ (Slack_growth 0))) :)
                                                                have q43 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42)
                                                                have q44 := @Nat.le_of_ble_eq_true (Nat.succ 0) 630000000 rfl
                                                                have q45 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q9 (Tropic.Step.one q4)) (@Iff.refl _) (Slack_gap q44)
                                                                have q46 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                      (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) 2 q9 15 rfl rfl
                                                                have q47 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v (EjS 17)) q5)
                                                                have q48 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q46 _ _ q29 q43 (Tropic.Step.cmp_z _ _ _ _ q45) q47
                                                                have q49 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v (SlackS 630000000))
                                                                                                   (Tropic.fork q4 2 (fun h => q9) fun h => Ej 17)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 17)) fun h =>
                                                                  Ej 0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 7 (fun h => q10) fun h => Tropic.Op.sub q4 q9 q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                                have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q46 q45 q8 _ (Tropic.Mag.plus _ _ _ _ q20 _ q48) q49
                                                                have q52 := fun (q1 : ¬SlackS 630000000 ≤ EjS 17) => have q13 := (Tropic.Step.cmp_z q4 (Scale.v (EjS 17)) (Scale.v (SlackS 630000000)) (Tropic.Step.one q4) q1 :);
                                                                  have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11 (And.left (SlackS_cmp 630000000)) q13 (Tropic.Mag.rightMark _ _ _ _ q14) :);
                                                                  have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q12 q1 q8 _ q15 q16 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q50) :)
                                                                exact Classical.byContradiction q52)
  refine ⟨?_,⟨?_,Rigging.polar g (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Hy ℝ) := hnatCast notches
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Q 300000000
                                      let q7 := Tropic.Step.zero q5
                                      have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                                      let q10 := Tropic.Step.one q5
                                      have q11 := Tropic.Step.cmp_link q5 (Scale.v (M z).r) q6 q10 (@And.right _ _ (@QS_cmp _)) q9
                                      let q13 := Slack 630000000
                                      have q15 := fun (q12 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 q7 q13) (@And.left _ _ (@Slack_growth _))
                                        (Tropic.Step.of_zero q5 q13 true q12)
                                      let q16 := Scale.v (SlackS 630000000)
                                      have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q13) fun h => Tropic.Op.sub q5 q2 q13) }) 2 q13 7 rfl rfl
                                      have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q13) fun h => Tropic.Op.sub q5 q2 q13) }) 0 q10 7 rfl rfl
                                      have q19 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (And.right (SlackS_cmp 630000000)) q15 (Tropic.Mag.rootMark q5 q16)
                                      have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q13) fun h => Tropic.Op.sub q5 q2 q13) }) 3
                                        (Tropic.Op.sub q5 q2 q13) 7 rfl rfl
                                      have q22 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q13) (@SlackN_cast _))
                                      have q31 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q13) fun h => Tropic.Op.sub q5 q2 q13) }) 1 q2 7 rfl rfl
                                      have q32 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q13) fun h => Tropic.Op.sub q5 q2 q13) }) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q34 := fun (q1 : ¬Scale.Mod (SlackS 630000000) q2) => have q27 := (fun (q25 : Tropic.Good q5 true true q2) => have q26 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (SlackN 630000000)) q25 :);
                                        (Tropic.Step.cmp_z q5 q16 q2 q10 q1 q26 :) :); have q29 := (fun (q20 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q13) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q21 q22) :);
                                        have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q13 _ q17 q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                        (@Tropic.Op.subRow q5 q2 q13))) _ q23 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q13) fun h =>
                                        Tropic.Op.sub q5 q2 q13) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 7 3))))) q24 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q27 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q17
                                        (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 q16 q2 q10 q1) (Tropic.Mag.twoMark q5 q16) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q31 q1 q11 _
                                        (Tropic.Mag.plus _ _ _ _ q19 _ q30) q32 :); (Tropic.Mag.finish _ _ q33 :)
                                      exact Classical.byContradiction q34)),Rigging.runner g z.depth_mod⟩,
    (z.M.windup z.degree).choose_spec,?_⟩
  · have : (0:ℝˢ) < notches := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := Slack 630000000
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast notches) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast notches) }) 0 (Tropic.Op.sub q4
                                     (hnatCast notches) q2) 7 rfl rfl
                                   have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast notches) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast notches) }) 1 q2 7 rfl rfl
                                   have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast notches) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast notches) }) 2
                                     (hnatCast notches) 7 rfl rfl
                                   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 (hnatCast notches) q2)
                                   have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                   have q13 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q2) (@SlackN_cast _))
                                   have q16 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast notches))) => have q11 := (fun (q10 : ¬Tropic.Good q4 true true (hnatCast notches)) => q1 (@Iff.mpr _ _
                                     (@Tropic.Op.ltNot q4 _ _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 7 2))) q12 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 q13) :);
                                     (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast notches) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast notches) }) true q2 true (Tropic.Pack.spot
                                        (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q9 _ q14) 0
                                        (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :)
                                   exact Classical.byContradiction q16)
    exact_mod_cast this
  · have p : (0:ℝˢ) < StageSize.rolls := by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := Q 500000000
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             have q5 := Tropic.Op.subRow q4 (hnatCast StageSize.rolls) q2
                                             have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast StageSize.rolls) q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                               hnatCast StageSize.rolls) }) 0 (Tropic.Op.sub q4 (hnatCast StageSize.rolls) q2) 7 rfl rfl
                                             have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast StageSize.rolls) q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                               hnatCast StageSize.rolls) }) 1 q2 7 rfl rfl
                                             have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast StageSize.rolls) q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                               hnatCast StageSize.rolls) }) 2 (hnatCast StageSize.rolls) 7 rfl rfl
                                             have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q5)
                                             have q13 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q2) (@QN_cast _))
                                             have q17 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast StageSize.rolls))) => have q11 := (fun (q10 : ¬Tropic.Good q4 true true (hnatCast StageSize.rolls)) => q1 (@Iff.mpr _ _
                                               (@Tropic.Op.ltNot q4 _ _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q8 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 7 2))) q12 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q6 q13) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q9) _ q14 :);
                                               (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast StageSize.rolls) q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                  hnatCast StageSize.rolls) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                  (Tropic.Pack.spot (Nat.pow 7 0)))) q15 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Q_large _))) :)
                                             exact Classical.byContradiction q17)
    apply z.M.notch_span p
    have e : z.M.n = QN 1000000000 := z.size.n
    rw [e]
    change hlog (Q _) + _ + hlog (Q _) ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := hlog (Q 1000000000)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := hlog 2
     let q5 := Q 500000000
     let q6 := hlog q5
     let q7 := q2 + q4 + q6
     let q8 := hnatCast notches * q4
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := Tropic.Step.one q10
     have q12 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q10 q11 2) (Tropic.Op.oneRow q10)
     let q13 := Slack 630000000
     let q14 := Q 0
     let q15 := Q 509999999
     let q16 : (Tropic.Basis q10) := { base := 19, env := Tropic.fork q10 12 (Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Tropic.Op.inv q10 2) (Tropic.fork q10 1 (fun h => q11) fun h => 1 / 2)) (Tropic.fork q10 3
                                         (fun h => Tropic.Op.sub q10 (1 / 2) q4) (Tropic.fork q10 4 (fun h => q4) fun h => q2))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => q2 + q4) (Tropic.fork q10 7 (fun h => q6) fun h => q7))
                                         (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => Tropic.Op.sub q10 q7 q8) fun h => q8) (Tropic.fork q10 11 (fun h => Tropic.Op.sub q10 q4 q11) fun h => q13)))) (Tropic.fork q10 19 (Tropic.fork q10 15
       (Tropic.fork q10 13 (fun h => hnatCast notches) (Tropic.fork q10 14 (fun h => Tropic.Op.sub q10 (hnatCast notches) q13) fun h => Tropic.Step.cost q10 q2)) (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q14) fun h =>
       Tropic.Step.cost q10 q14) (Tropic.fork q10 18 (fun h => Q 300000000) fun h => Tropic.Step.cost q10 (Q 300000000)))) (Tropic.fork q10 22 (Tropic.fork q10 20 (fun h => Q 400000000) (Tropic.fork q10 21 (fun h => Tropic.Step.cost q10
       (Q 400000000)) fun h => q5)) (Tropic.fork q10 24 (Tropic.fork q10 23 (fun h => Tropic.Step.cost q10 q5) fun h => q15) (Tropic.fork q10 25 (fun h => Tropic.Step.cost q10 q15) fun h => Tropic.Step.cost q10 q6)))) }
     have q17 := Tropic.spot_intro q10 q16 0 (Tropic.Op.inv q10 2) 19 rfl rfl
     have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q16 2 (1 / 2) 19 rfl rfl) _ _ q17 _ _ q12
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q18 2) _ (@Tropic.Lin.rzTimes q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 3 _ 19 rfl rfl) q4 _ (@Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) _ _
       (Tropic.spot_intro q10 q16 2 (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q10 _ q4)) 2)
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) 2 1 (@Tropic.Op.scaleInv _ _ 0 1 (@Tropic.Op.castRow _ 2))) _ q19
     let q23 := Tropic.Step.two q10
     have q24 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 14 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q10 q16 12 q13 19 rfl rfl) _ _
       (@Tropic.spot_intro q10 q16 13 _ 19 rfl rfl) (@Tropic.Op.subRow q10 _ q13)))
     have q25 := Tropic.spot_intro q10 q16 13 (hnatCast notches) 19 rfl rfl
     have q26 := Tropic.spot_intro q10 q16 14 (Tropic.Op.sub q10 (hnatCast notches) q13) 19 rfl rfl
     have q27 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 _ q13) (@SlackN_cast _))
     have q30 := fun (q22 : ¬Tropic.Cmp q10 q23 q13 (hnatCast notches)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q25 q22) (Tropic.Pack.spot
       (Nat.pow 19 14)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q26 q27) :); (Tropic.Lin.finish q10 q16 true q13 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q10 q16 12 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 0
                                                                           (@Tropic.checked q10 q16 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q13) (@And.left _ _ (@Slack_growth _))) :)
     let q32 := Tropic.Step.zero q10
     have q34 := fun (q31 : Tropic.Good q10 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q10 true true q13) (Tropic.Op.ltNot q10 q32 q13) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q10 q13 true q31)
     have q35 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q34
     have q39 := Tropic.spot_intro q10 q16 3 (Tropic.Op.sub q10 (1 / 2) q4) 19 rfl rfl
     have q40 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (1 / 2) q4)) (Tropic.Op.leSub q10 (1 / 2) q4) (@And.left _ _ hlog_two)
     have q41 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q39 q40) 2
     have q44 := fun (q36 : ¬Tropic.Cmp q10 q23 q11 q4) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) q36 :); have q38 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 4))) q37 2 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q20) _ (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) :);
       (Tropic.Lin.finish q10 q16 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 19 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2)))
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2))) q42 0 (@Tropic.checked q10 q16 _ 19 rfl rfl)
          (Tropic.Step.pos_one q10) :)
     have q45 := @Nat.le_of_ble_eq_true (Nat.succ 0) 300000000 rfl
     have q46 := @Iff.mp _ (¬Tropic.Cmp q10 q14 (Q 300000000) q11) (@Iff.refl _) (Q_gap q45)
     have q47 := Tropic.Step.cmp_link q10 (Scale.v (M z).r) (Q 300000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q46)
     have q48 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47
     have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 9 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q10 q16 10 q8 19 rfl rfl) q7 _
       (@Tropic.spot_intro q10 q16 8 q7 19 rfl rfl) (@Tropic.Op.subRow q10 q7 q8))) _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 11 _ 19 rfl rfl) q11 _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) q4 _
       (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) (@Tropic.Op.subRow q10 q4 q11))
     have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q16 _ (@Tropic.Lin.radd q10 q16 q2 _ (@Tropic.spot_intro q10 q16 5 q2 19 rfl rfl) q4 _ (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) _ _
       (@Tropic.spot_intro q10 q16 6 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 6 _ 19 rfl rfl) q6 _ (@Tropic.spot_intro q10 q16 7 q6 19 rfl rfl) q7 _
       (@Tropic.spot_intro q10 q16 8 q7 19 rfl rfl) rfl)) _ q51
     have q54 := @Iff.mp _ (¬Tropic.Cmp q10 q15 q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
     have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl)
     have q56 := Tropic.Mag.ofUnit _ _ q15 _ (@Tropic.Mag.negUnit q10 q16 _ (@Tropic.Mag.ofMul q10 q16 _ _ q25 q4 _ (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) q8 _ (Tropic.spot_intro q10 q16 10 q8 19 rfl rfl) rfl
       (@Tropic.Step.prod_nz q10 _ q4 q8 rfl q35 q48)))
     have q57 := Tropic.Mag.ofUnit _ _ q15 _ q55
     have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q16 12 q13 19 rfl rfl) _ _ q25 (Classical.byContradiction q30) q34 (Tropic.Mag.twoMark q10 q15)
     have q62 := fun (q53 : Tropic.Cmp q10 q23 q8 q11) => have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q10 q16 q15 _ (@Tropic.Mag.weak q10 q16 q15 q23 q11 _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) q4 _
       (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) (Classical.byContradiction q44) q47 (Tropic.Mag.twoMark q10 q15)) _ (@Tropic.Mag.weak q10 q16 q15 q23 q8 _ (Tropic.spot_intro q10 q16 10 q8 19 rfl rfl) q11 _
       (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) q53 (@Tropic.Step.prod_nz q10 _ q4 q8 rfl q35 q48) (Tropic.Mag.twoMark q10 q15))) :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q56) _ q59 :);
       have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 12 q13 19 rfl rfl) q54 q47 _ q60 (@Tropic.checked q10 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
     have q63 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) q62
     have q65 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q2) q14) (Q 300000000)) (Q 400000000)) q5) _ (@Tropic.Mag.negUnit q10 q16 _
       (@Tropic.Mag.ofMul q10 q16 _ _ q25 q4 _ (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) q8 _ (Tropic.spot_intro q10 q16 10 q8 19 rfl rfl) rfl (@Tropic.Step.prod_nz q10 _ q4 q8 rfl q35 q48)))
     have q66 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q2) q14) (Q 300000000)) (Q 400000000)) q5)
     have q67 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q66)
     have q68 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q67)
     have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q16 15 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q68)
     have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q16 _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) 2) _ (Tropic.Mag.plus _ _ _ _ q65 _ q69)
     have q73 := fun (q71 : Tropic.Good q10 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q10 true true q2) (Tropic.Op.ltNot q10 q32 q2) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q10 q2 true q71)
     have q74 := Tropic.spot_intro q10 q16 15 (Tropic.Step.cost q10 q2) 19 rfl rfl
     have q75 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q2) q14) (Q 300000000)) (Q 400000000)) q5)
     have q76 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q16 5 q2 19 rfl rfl) _ _ q74 (Tropic.Step.cost_lb q10 q2) q73 q75
     have q77 := Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.weak q10 q16 _ q23 q13 _ (Tropic.spot_intro q10 q16 12 q13 19 rfl rfl) _ _ q25 (Classical.byContradiction q30) q34 q75)
     have q80 := @Iff.mp _ (¬Tropic.Cmp q10 q2 q14 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
     have q83 := fun (q81 : Tropic.Good q10 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q10 true true q14) (Tropic.Op.ltNot q10 q32 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q14 true q81)
     have q84 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q16 16 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 17 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 q14) q83 q75
     have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q16 _ q14 _ (@Tropic.spot_intro q10 q16 17 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q14 (Tropic.Mag.leftMark _ _ _ _ q67))) _ q84
     have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ q85
     have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 16 q14 19 rfl rfl) q80 q47 _ q86 (@Tropic.checked q10 q16 _ 19 rfl rfl)
     have q88 := Tropic.spot_intro q10 q16 18 (Q 300000000) 19 rfl rfl
     have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.marked q10 q16 _ _ _ (@Tropic.spot_intro q10 q16 19 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ q67)) _
       (@Tropic.Mag.weak q10 q16 _ q23 _ _ q88 _ _ (@Tropic.spot_intro q10 q16 19 _ 19 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q46) q75))
     have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ q88 q46 q47 _ q89 (@Tropic.checked q10 q16 _ 19 rfl rfl)
     have q92 := Tropic.spot_intro q10 q16 20 (Q 400000000) 19 rfl rfl
     have q93 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q94 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 300000000) (Q 400000000) q11) (@Iff.refl _) (Q_gap q93)
     have q95 := Tropic.Mag.weak _ _ _ q23 _ _ q92 _ _ (@Tropic.spot_intro q10 q16 21 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 (Q 400000000)) (Tropic.Step.cmp_z _ _ _ _ q94) q75
     have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q16 _ _ _ (@Tropic.spot_intro q10 q16 21 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q66))) _ q95
     have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ q96
     have q98 := Tropic.checked q10 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20))))))) 19 rfl rfl
     have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ q92 q94 q47 _ q97 q98
     have q100 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
     have q101 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 400000000) q5 q11) (@Iff.refl _) (Q_gap q100)
     have q102 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q16 22 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 23 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 q5) (Tropic.Step.cmp_z _ _ _ _ q101) q75
     have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q16 _ q5 _ (@Tropic.spot_intro q10 q16 23 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q5 q66)) _ q102
     have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ q103
     have q105 := Tropic.checked q10 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 22))))))) 19 rfl rfl
     have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 22 q5 19 rfl rfl) q101 q47 _ q104 q105
     have q108 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 509999999 rfl
     have q109 := @Iff.mp _ (¬Tropic.Cmp q10 q5 q15 q11) (@Iff.refl _) (Q_gap q108)
     have q110 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q16 24 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 25 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 q15) (Tropic.Step.cmp_z _ _ _ _ q109) q75
     have q111 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q16 _ q15 _ (@Tropic.spot_intro q10 q16 25 _ 19 rfl rfl) (@Tropic.Mag.leftMark q10 _ q15 q2 q68)) _ q110
     have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ q111
     have q113 := Tropic.checked q10 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 24))))))) 19 rfl rfl
     have q114 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 24 q15 19 rfl rfl) q109 q47 _ q112 q113
     have q116 := fun (q64 : Tropic.Cmp q10 q23 q8 q2) => have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.weak q10 q16 _ q23 q11 _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) q4 _
       (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) (Classical.byContradiction q44) q47 q75) _ (@Tropic.Mag.weak q10 q16 _ q23 q8 _ (Tropic.spot_intro q10 q16 10 q8 19 rfl rfl) q2 _ (Tropic.spot_intro q10 q16 5 q2 19 rfl rfl) q64
       (@Tropic.Step.prod_nz q10 _ q4 q8 rfl q35 q48) q75)) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 12 q13 19 rfl rfl) q54 q47 _
       (Tropic.Mag.plus _ _ _ _ q70 _ q78) (@Tropic.checked q10 q16 _ 19 rfl rfl) :); have q91 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q79 q87) q90 :); have q107 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q91 q99) q106 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q107 q114) :)
     have q117 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q16 5 q2 19 rfl rfl) q116
     have q118 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q117
     have q119 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q52) _ q118
     have q121 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q6) q14) (Q 300000000)) (Q 400000000)) q5) _ (@Tropic.Mag.negUnit q10 q16 _
       (@Tropic.Mag.ofMul q10 q16 _ _ q25 q4 _ (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) q8 _ (Tropic.spot_intro q10 q16 10 q8 19 rfl rfl) rfl (@Tropic.Step.prod_nz q10 _ q4 q8 rfl q35 q48)))
     have q122 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q6) q14) (Q 300000000)) (Q 400000000)) q5)
     have q123 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q122)
     have q124 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q123)
     have q125 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q16 26 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q124)
     have q126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q16 _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) 2) _ (Tropic.Mag.plus _ _ _ _ q121 _ q125)
     have q129 := fun (q127 : Tropic.Good q10 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q10 true true q6) (Tropic.Op.ltNot q10 q32 q6) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q10 q6 true q127)
     have q130 := Tropic.spot_intro q10 q16 26 (Tropic.Step.cost q10 q6) 19 rfl rfl
     have q131 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q6) q14) (Q 300000000)) (Q 400000000)) q5)
     have q132 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q10 q16 7 q6 19 rfl rfl) _ _ q130 (Tropic.Step.cost_lb q10 q6) q129 q131
     have q133 := Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.weak q10 q16 _ q23 q13 _ (Tropic.spot_intro q10 q16 12 q13 19 rfl rfl) _ _ q25 (Classical.byContradiction q30) q34 q131)
     have q136 := @Iff.mp _ (¬Tropic.Cmp q10 q6 q14 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
     have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.marked q10 q16 _ q14 _ (@Tropic.spot_intro q10 q16 17 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q14
       (Tropic.Mag.leftMark _ _ _ _ q123))) _ (@Tropic.Mag.weak q10 q16 _ q23 q14 _ (Tropic.spot_intro q10 q16 16 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 17 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 q14) q83 q131))
     have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 16 q14 19 rfl rfl) q136 q47 _ q137 (@Tropic.checked q10 q16 _ 19 rfl rfl)
     have q139 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.marked q10 q16 _ _ _ (@Tropic.spot_intro q10 q16 19 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ q123)) _
       (@Tropic.Mag.weak q10 q16 _ q23 _ _ q88 _ _ (@Tropic.spot_intro q10 q16 19 _ 19 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q46) q131))
     have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ q88 q46 q47 _ q139 (@Tropic.checked q10 q16 _ 19 rfl rfl)
     have q142 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.marked q10 q16 _ _ _ (@Tropic.spot_intro q10 q16 21 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _
       (Tropic.Mag.leftMark _ _ _ _ q122))) _ (@Tropic.Mag.weak q10 q16 _ q23 _ _ q92 _ _ (@Tropic.spot_intro q10 q16 21 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 (Q 400000000)) (Tropic.Step.cmp_z _ _ _ _ q94) q131))
     have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ q92 q94 q47 _ q142 q98
     have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.marked q10 q16 _ q5 _ (@Tropic.spot_intro q10 q16 23 _ 19 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q5 q122)) _
       (@Tropic.Mag.weak q10 q16 _ q23 q5 _ (Tropic.spot_intro q10 q16 22 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 23 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 q5) (Tropic.Step.cmp_z _ _ _ _ q101) q131))
     have q145 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 22 q5 19 rfl rfl) q101 q47 _ q144 q105
     have q147 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q16 _ _ q55) _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.marked q10 q16 _ q15 _ (@Tropic.spot_intro q10 q16 25 _ 19 rfl rfl) (@Tropic.Mag.leftMark q10 _ q15 q6 q124)) _
       (@Tropic.Mag.weak q10 q16 _ q23 q15 _ (Tropic.spot_intro q10 q16 24 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 25 _ 19 rfl rfl) (Tropic.Step.cost_lb q10 q15) (Tropic.Step.cmp_z _ _ _ _ q109) q131))
     have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 24 q15 19 rfl rfl) q109 q47 _ q147 q113
     have q150 := fun (q120 : Tropic.Cmp q10 q23 q8 q6) => have q134 := (Tropic.Mag.plus _ _ _ _ q133 _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.weak q10 q16 _ q23 q11 _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) q4 _
       (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) (Classical.byContradiction q44) q47 q131) _ (@Tropic.Mag.weak q10 q16 _ q23 q8 _ (Tropic.spot_intro q10 q16 10 q8 19 rfl rfl) q6 _ (Tropic.spot_intro q10 q16 7 q6 19 rfl rfl) q120
       (@Tropic.Step.prod_nz q10 _ q4 q8 rfl q35 q48) q131)) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q10 q16 12 q13 19 rfl rfl) q54 q47 _
       (Tropic.Mag.plus _ _ _ _ q126 _ q134) (@Tropic.checked q10 q16 _ 19 rfl rfl) :); have q141 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q135 q138) q140 :); have q146 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q141 q143) q145 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q146 q148) :)
     have q151 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q16 7 q6 19 rfl rfl) q150
     have q156 := Tropic.spot_intro q10 q16 11 (Tropic.Op.sub q10 q4 q11) 19 rfl rfl
     have q157 := @Iff.mp (q4 ≤ 1) (Tropic.Good q10 true true (Tropic.Op.sub q10 q4 q11)) (Tropic.Op.leSub q10 q4 q11) (@And.right _ _ hlog_two)
     have q169 := fun (q1 : ¬q7 ≤ q8) => have q154 := (fun (q152 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q7 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q7 q8) (@Tropic.Step.sign_cover q10 _ q152)) :);
       have q155 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q10 q16 9 _ 19 rfl rfl) (Classical.byContradiction q154) :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q155 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q156 q157) :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q151 _ q158 :); have q161 := (fun
       (q50 : ¬Tropic.Good q10 true true q8) => Tropic.Lin.finish q10 q16 true q8 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q10 q16 10 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
       (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Lin.plus _ _ _ _ _ q119 _ q159) 0 (@Tropic.checked q10 q16 _ 19 rfl rfl) q50 :); have q164 := (fun (q21 : Tropic.Good q10 true false q4) =>
       have q49 := (Tropic.Step.prod_sign q10 (hnatCast notches) q4 q8 rfl false false (trop_hnatCast (SlackN 630000000)) q21 :); have q162 := (Tropic.Step.sign_zero _ _ q49 (Classical.byContradiction q161) :); (Tropic.Step.prod_nz q10
       (hnatCast notches) q4 q8 rfl q35 q48 q162 :) :); have q165 := (Tropic.Lin.ofGood _ _ true q11 true _ _ (Tropic.spot_intro q10 q16 4 q4 19 rfl rfl) (Tropic.Step.sign_cover _ _ q164) :); have q166 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q165 2 :); have q167 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q20) _ (Tropic.Lin.plus _ _ _ _ _ q166 _ q41) :);
       (Tropic.Lin.finish q10 q16 true q11 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 19 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2)))
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 2))) q167 0 (@Tropic.checked q10 q16 _ 19 rfl rfl)
          (Tropic.Step.pos_one q10) :)
     exact Classical.byContradiction q169)
  · change 1 ≺ₐ[(EjS 17).v] (rowCount:ℝˢ); (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := Scale.v (EjS 17)
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Q 300000000
                                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                              (Tropic.Step.of_zero q5 q6 true q3)
                                            let q9 := (M z).toSettings
                                            let q10 := Tropic.Step.one q5
                                            have q11 := Tropic.Step.cmp_link q5 (Scale.v q9.r) q6 q10 (@And.right _ _ (@QS_cmp _)) q8
                                            let q15 := Tropic.Step.two q5
                                            let q16 := Slack 0
                                            let q17 := Tropic.Step.cost q5 q2
                                            let q18 := Scale.v q9.G
                                            let q19 := Q 510000000
                                            let q20 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q17) (Tropic.fork q5 1 (fun h => q10) fun h => q2)) (Tropic.fork q5 4
                                                                               (Tropic.fork q5 3 (fun h => Ej 18) fun h => hnatCast rowCount) (Tropic.fork q5 5 (fun h => q18) fun h => Tropic.Op.sub q5 q18 q2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (hnatCast rowCount) (Ej 18)) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (Ej 0) q19) fun h => q19)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h =>
                                              Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) (Ej 18)) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 q16 q19) fun h => q16))) }
                                            have q21 := Tropic.spot_intro q5 q20 7 (Tropic.Op.sub q5 (hnatCast rowCount) (Ej 18)) 19 rfl rfl
                                            have q22 := Tropic.spot_intro q5 q20 4 (hnatCast rowCount) 19 rfl rfl
                                            have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q20 3 (Ej 18) 19 rfl rfl) _ _ q22 (Tropic.Op.subRow q5 (hnatCast rowCount) (Ej 18))
                                            have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 8 _ 19 rfl rfl) q19 _ (@Tropic.spot_intro q5 q20 9 q19 19 rfl rfl) _ _
                                              (@Tropic.spot_intro q5 q20 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q19))
                                            have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
                                            have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzPlus q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 11 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3
                                              (Ej 18) 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q20 10 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 12 _ 19 rfl rfl) q19 _
                                              (@Tropic.spot_intro q5 q20 9 q19 19 rfl rfl) q16 _ (@Tropic.spot_intro q5 q20 13 q16 19 rfl rfl) (@Tropic.Op.subRow q5 q16 q19)))
                                            have q27 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hnatCast rowCount) (Ej 18))) (Tropic.Op.eqSub q5 (hnatCast rowCount) (Ej 18)) (EjN_cast 18)
                                            have q28 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q21 (Tropic.Step.of_zero _ _ false q27)
                                            have q31 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q19)) (Tropic.Op.eqSub q5 (Ej 0) q19) (And.left (And.right (Ej_trigger 0)))
                                            have q32 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q5 q20 8 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q31)
                                            have q33 := Tropic.spot_intro q5 q20 11 (Tropic.Op.sub q5 (Ej 0) (Ej 18)) 19 rfl rfl
                                            have q34 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 18))) (Tropic.Op.leSub q5 (Ej 0) (Ej 18)) (@And.left _ _ (@Ej_trigger _))
                                            have q35 := And.right (And.right (And.right (Slack_growth 0)))
                                            have q36 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q16 q19)) (Tropic.Op.eqSub q5 q16 q19) q35
                                            have q37 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q5 q20 12 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ true q36)
                                            have q38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q33 q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q37
                                            have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q32 _ q38
                                            have q41 := fun (q14 : ¬Tropic.Cmp q5 q15 q16 (hnatCast rowCount)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
                                              (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q14) (Tropic.Pack.spot (Nat.pow 19 7)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q26) _ q29 :);
                                              (Tropic.Lin.finish q5 q20 true q16 true (Tropic.Pack.spot (Nat.pow 19 13)) (@Tropic.spot_intro q5 _ 13 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q39) 0 (@Tropic.checked q5 q20 _ 19 rfl rfl) (@Iff.mp _ _
                                              (@Tropic.Op.ltNot q5 _ q16) (@And.left _ _ (Slack_growth 0))) :)
                                            have q42 := @Nat.le_of_ble_eq_true (Nat.succ 0) 630000000 rfl
                                            have q43 := @Iff.mp _ (¬Tropic.Cmp q5 (Slack 630000000) q16 q10) (@Iff.refl _) (Slack_gap q42)
                                            have q44 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q43)
                                            have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q20 1 q10 19 rfl rfl)
                                            have q46 := Tropic.Mag.ofUnit _ _ (Ej 17) _ (Tropic.Mag.negUnit _ _ _ q45)
                                            have q48 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q45)
                                            have q51 := fun (q49 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q49)
                                            have q58 := Tropic.Lin.ofGood _ _ false q18 true _ _ (@Tropic.spot_intro q5 q20 6 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q18 q2) rfl)
                                            have q61 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q9)))
                                            have q62 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q9.h) q18 q10) (@Iff.refl _) (And.right (And.right q61))
                                            have q64 := fun (q56 : ¬Tropic.Cmp q5 q15 q18 q2) => have q57 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q20 2 q2 19 rfl rfl) q56 :); have q59 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q18 _
                                              (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 6 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q20 2 q2 19 rfl rfl) q18 _ (Tropic.spot_intro q5 q20 5 q18 19 rfl rfl)
                                              (@Tropic.Op.subRow q5 q18 q2))) _ q59 :); (Tropic.Lin.finish q5 q20 false q18 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q5 q20 5 q18 19 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) q60 0
                                                                                           (@Tropic.checked q5 q20 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q62) :)
                                            have q65 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q62)
                                            have q66 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q20 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 0 q17 19 rfl rfl) (Tropic.Step.cost_lb q5 q2) q65 (Tropic.Mag.rootMark q5 q15)
                                            have q67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 5 q18 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 2 q2 19 rfl rfl) (Classical.byContradiction q64) (Tropic.Step.cmp_z _ _ _ _ q62)
                                              (Tropic.Mag.rootMark q5 q15)
                                            have q69 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q18 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q9))
                                            have q70 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))) 19 rfl rfl
                                            have q72 := fun (q47 : Tropic.Cmp q5 q15 q17 q10) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q17 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q10 19 rfl rfl) q47 q51
                                              (Tropic.Mag.rootMark q5 q15) :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q17 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q48 _ q52)
                                              (@Tropic.checked q5 q20 _ 19 rfl rfl) :); have q54 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q17 19 rfl rfl) q53 :); have q55 := (Tropic.Mag.plus _ _ _ _
                                              (Tropic.Mag.ofUnit _ _ q15 _ q45) _ q54 :); have q68 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro q5 q20 1 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 5 q18 19 rfl rfl) q69 q11 _ q68 q70 :); (Tropic.Mag.finish _ _ q71 :)
                                            have q73 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q20 0 q17 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 2 q2 19 rfl rfl) (Tropic.Step.cost_ub _ _ q72) q51 (Tropic.Mag.twoMark q5
                                              (Ej 17))
                                            have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q10 19 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q65 (Tropic.Mag.rootMark q5 (Ej 17))
                                            have q75 := Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74)
                                            have q76 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q17 19 rfl rfl) _ q75 (@Tropic.checked q5 q20 _ 19 rfl rfl)
                                            have q79 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 18 rfl)
                                            have q80 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) (Ej 18) q10) (@Iff.refl _) q79
                                            have q83 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.swap
                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) 1))) 19 rfl rfl
                                            have q85 := fun (q78 : ¬Tropic.Cmp q5 q15 (Ej 18) (hnatCast rowCount)) => have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
                                              (Tropic.Lin.ofSmall _ _ false _ true _ _ q22 q78) (Tropic.Pack.spot (Nat.pow 19 7)) (@Tropic.Lin.ofGood q5 q20 _ _ _ _ _ q21 q27) :); have q82 := (Tropic.Lin.plus _ _ _ _ _
                                              (@Tropic.Lin.ofZero q5 q20 _ _ _ (Tropic.Lin.rzNeg _ _ _ q23)) _ q81 :);
                                              (Tropic.Lin.finish q5 q20 false (Ej 18) true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q5 q20 3 (Ej 18) 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 7)))) q82 0 q83 (Tropic.Step.cmp_z _ _ _ _ q80) :)
                                            have q86 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 3 (Ej 18) 19 rfl rfl) _ _ q22 (Classical.byContradiction q85) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q5 (Ej 17))
                                            have q87 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 19 3)))))) 19 rfl rfl
                                            have q89 := fun (q1 : ¬Much q2 1 (hnatCast rowCount)) => have q13 := (fun (q12 : ¬Tropic.Cmp q5 q2 (hnatCast rowCount) q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
                                              have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q20 1 q10 19 rfl rfl) (Classical.byContradiction q13) q44 q76 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro q5 q20 1 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 (Ej 18) 19 rfl rfl) q80 q11 _ (Tropic.Mag.plus _ _ _ _ q77 _ q86) q87 :); (Tropic.Mag.finish _ _ q88 :)
                                            exact Classical.byContradiction q89)

abbrev Guards := z.H.Guards notches rowCount

lemma guards_small : (EjS 18).Small z.Guards :=
  z.M.guardTrim (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 : (Hy ℝ) := hnatCast notches
                     have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 18 rfl)
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 18) q6) (@Iff.refl _) q3
                     have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 18)) (Ej 18) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                     let q9 := Slack 630000000
                     let q10 := Slack 0
                     let q11 := Q 510000000
                     let q12 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q9)) (Tropic.fork q5 3 (fun h => q9)
                                                        (Tropic.fork q5 4 (fun h => q10) fun h => Ej 18))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q2 q9) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 18))
                       fun h => Ej 0)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 (Ej 0) q11) (Tropic.fork q5 10 (fun h => q11) fun h => Tropic.Op.sub q5 q10 q11))) }
                     have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl)
                     have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v (EjS 18)) q9) _ q13
                     have q15 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q9) 15 rfl rfl
                     have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v (EjS 18)) q9)
                     have q17 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q16)
                     have q20 := fun (q18 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Slack_growth _))
                       (Tropic.Step.of_zero q5 q9 true q18)
                     let q21 := Tropic.Step.two q5
                     have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v (EjS 18)) q9)
                     have q23 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q5 q12 3 q9 15 rfl rfl) _ _ q15 (Tropic.Step.cost_lb q5 q9) q20 q22
                     have q26 := Tropic.spot_intro q5 q12 6 (Tropic.Op.sub q5 q2 q9) 15 rfl rfl
                     have q27 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q9) (@SlackN_cast _))
                     have q38 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
                     have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) q11 _ (@Tropic.spot_intro q5 q12 10 q11 15 rfl rfl) _ _
                       (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q11))) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 11 _ 15 rfl rfl) q11 _ (@Tropic.spot_intro q5 q12 10 q11 15 rfl rfl) q10 _
                       (Tropic.spot_intro q5 q12 4 q10 15 rfl rfl) (@Tropic.Op.subRow q5 q10 q11))
                     have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 7 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 (Ej 18) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl)
                       (@Tropic.Op.subRow q5 _ _)) _ q41
                     have q45 := Tropic.spot_intro q5 q12 7 (Tropic.Op.sub q5 (Ej 0) (Ej 18)) 15 rfl rfl
                     have q46 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 18))) (Tropic.Op.leSub q5 (Ej 0) (Ej 18)) (@And.left _ _ (@Ej_trigger _))
                     have q47 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q11)) (Tropic.Op.eqSub q5 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                     have q48 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q47)
                     have q49 := And.right (And.right (And.right (Slack_growth 0)))
                     have q50 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q10 q11)) (Tropic.Op.eqSub q5 q10 q11) q49
                     have q51 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q12 11 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q50)
                     have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 9)) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q51
                     have q53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q45 q46) _ q52
                     have q55 := fun (q40 : ¬Tropic.Promo q5 true q10 (Ej 18)) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 (Ej 18) 15 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _ _
                       (Tropic.Lin.ofZero _ _ true q10 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q43 :);
                       (Tropic.Lin.finish q5 q12 true q10 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q12 4 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 10)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q53) 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q10)
                       (@And.left _ _ (Slack_growth 0))) :)
                     have q56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55)
                     have q57 := @Nat.le_of_ble_eq_true (Nat.succ 0) 630000000 rfl
                     have q58 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (Slack_gap q57)
                     have q59 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q5 q12 4 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 (Ej 18) 15 rfl rfl) q56 (Tropic.Step.cmp_z _ _ _ _ q58) q22
                     have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q12 _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                       (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.leftMark q5 _ _ q9 q16)) _ q59
                     have q61 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) 15 rfl rfl
                     have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 15 rfl rfl) q58 q8 _ q60 q61
                     have q64 := fun (q1 : ¬Scale.Mod (EjS 18) q2) => have q33 := (fun (q30 : Tropic.Good q5 true true q2) => have q31 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (SlackN 630000000)) q30 :); (Tropic.Step.cmp_z q5 (Scale.v
                       (EjS 18)) q2 q6 q1 q31 :) :); have q35 := (fun (q24 : ¬Tropic.Cmp q5 q21 q2 q9) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 q9 15 rfl rfl) q24 :);
                       have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q26 q27) :);
                       have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q12 3 q9 15 rfl rfl) q2 _
                       (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))) _ q28 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) q29 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q33 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) _ _
                       (Tropic.spot_intro q5 q12 3 q9 15 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z q5 (Scale.v (EjS 18)) q2 q6 q1) q22 :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q17) _
                       (Tropic.Mag.plus _ _ _ _ q23 _ q36) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 15 rfl rfl) q1 q8 _ q37 q38 :);
                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q62) :)
                     exact Classical.byContradiction q64)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 : (Hy ℝ) := hnatCast rowCount
                                                                have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 18 rfl)
                                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                let q6 := Tropic.Step.one q5
                                                                have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 18) q6) (@Iff.refl _) q3
                                                                let q8 := Scale.v (EjS 18)
                                                                have q9 := Tropic.Step.cmp_link q5 q8 (Ej 18) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Ej 18) fun h =>
                                                                  Tropic.Op.sub q5 q2 (Ej 18)) }) 3 (Tropic.Op.sub q5 q2 (Ej 18)) 7 rfl rfl
                                                                have q12 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                                                                have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Ej 18) fun h =>
                                                                  Tropic.Op.sub q5 q2 (Ej 18)) }) 2 (Ej 18) 7 rfl rfl
                                                                have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Ej 18) fun h =>
                                                                  Tropic.Op.sub q5 q2 (Ej 18)) }) 1 q2 7 rfl rfl
                                                                have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Ej 18) fun h =>
                                                                  Tropic.Op.sub q5 q2 (Ej 18)) }) 0 q6 7 rfl rfl
                                                                have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Ej 18) fun h => Tropic.Op.sub q5 q2
                                                                  (Ej 18)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 7 1)))))) 7 rfl rfl
                                                                have q28 := fun (q1 : ¬Scale.Mod (EjS 18) q2) => have q18 := (fun (q16 : Tropic.Good q5 true true q2) => have q17 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
                                                                  (EjN 18)) q16 :); (Tropic.Step.cmp_z q5 q8 q2 q6 q1 q17 :) :); have q20 := (fun (q10 : ¬Tropic.Promo q5 true q2 (Ej 18)) => have q14 := (Tropic.Lin.plus _ _ _ _
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                                                  (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
                                                                  (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q14 :);
                                                                  (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Ej 18) fun h => Tropic.Op.sub q5 q2
                                                                  (Ej 18)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q15 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.promo_cmp _ _ _ _
                                                                  (Classical.byContradiction q20) :); have q23 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q22 _ _ q13 q21 (Tropic.Step.cmp_z q5 q8 q2 q6 q1)
                                                                  (Tropic.Mag.twoMark q5 q8) :); have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q8 q8 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _
                                                                  (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rootMark q5 q8)) _ q23 :);
                                                                  have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q22 q1 q9 _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
                                                                exact Classical.byContradiction q28)) (by 
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Slack 630000000
                                         have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                           (Tropic.Step.of_zero q4 q5 true q2)
                                         let q8 := Scale.v (SlackS 630000000)
                                         let q9 := Tropic.Step.one q4
                                         have q10 := Tropic.Step.cmp_link q4 q8 q5 q9 (@And.right _ _ (@SlackS_cmp _)) q7
                                         let q11 := Tropic.Step.cost q4 q8
                                         let q12 := Slack 0
                                         have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q14 := Q 510000000
                                         let q15 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 3 (fun h =>
                                                                            hnatCast (Params.depth (M z).toParams)) (Tropic.fork q4 4 (fun h => q12) fun h => Ej 18))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => 2) (Tropic.fork q4 7
                                           (fun h => Tropic.Op.sub q4 2 q8) fun h => Tropic.Op.sub q4 (Ej 0) (Ej 18))) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q14) (Tropic.fork q4 11 (fun h =>
                                           q14) fun h => Tropic.Op.sub q4 q12 q14))) }
                                         have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl)
                                         have q17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v (EjS 18)) q5) _ (Tropic.Mag.negUnit _ _ _ q16)
                                         let q19 := Tropic.Step.two q4
                                         have q20 := Tropic.Mag.ofUnit _ _ (Scale.v (EjS 18)) _ (Tropic.Mag.negUnit _ _ _ q16)
                                         have q23 := fun (q21 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q21)
                                         have q29 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v (EjS 18)) q5)
                                         have q32 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 6 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) 1 2
                                           (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 7 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 2 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 6 _ 15 rfl rfl)
                                           (@Tropic.Op.subRow q4 _ q8)))
                                         have q34 := Tropic.spot_intro q4 q15 7 (Tropic.Op.sub q4 2 q8) 15 rfl rfl
                                         have q35 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q8)) (Tropic.Op.leSub q4 2 q8) (Scale.two_le (SlackS 630000000))
                                         have q38 := fun (q31 : ¬Tropic.Promo q4 true q9 q8) => have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q8 15 rfl rfl) q31 :); have q36 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q34 q35) :);
                                           (Tropic.Lin.finish q4 q15 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 15 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                              (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 1 (@Tropic.checked q4 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                         have q39 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38)
                                         have q40 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v (EjS 18)) q5)
                                         have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (And.left (SlackS_cmp 630000000))
                                           (Tropic.Step.cmp_link _ q19 _ _ q39 q10) (Tropic.Mag.rightMark _ _ _ _ q40)
                                         have q44 := Tropic.spot_intro q4 q15 3 (hnatCast (Params.depth (M z).toParams)) 15 rfl rfl
                                         have q47 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) 15 rfl rfl
                                         have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 18 rfl)
                                         have q50 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 18) q9) (@Iff.refl _) q49
                                         have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 (Ej 18) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q50)
                                           (@Tropic.Mag.leftMark q4 _ _ q5 q40)
                                         have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 10 _ 15 rfl rfl) q14 _ (@Tropic.spot_intro q4 q15 11 q14 15 rfl rfl) _ _
                                           (@Tropic.spot_intro q4 q15 9 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ q14))) _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 12 _ 15 rfl rfl) q14 _
                                           (@Tropic.spot_intro q4 q15 11 q14 15 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 4 q12 15 rfl rfl) (@Tropic.Op.subRow q4 q12 q14))
                                         have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 8 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 (Ej 18) 15 rfl rfl) _ _
                                           (@Tropic.spot_intro q4 q15 9 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q53
                                         have q57 := Tropic.spot_intro q4 q15 8 (Tropic.Op.sub q4 (Ej 0) (Ej 18)) 15 rfl rfl
                                         have q58 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 18))) (Tropic.Op.leSub q4 (Ej 0) (Ej 18)) (@And.left _ _ (@Ej_trigger _))
                                         have q59 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q14)) (Tropic.Op.eqSub q4 (Ej 0) q14) (And.left (And.right (Ej_trigger 0)))
                                         have q60 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q4 q15 10 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q59)
                                         have q61 := And.right (And.right (And.right (Slack_growth 0)))
                                         have q62 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q12 q14)) (Tropic.Op.eqSub q4 q12 q14) q61
                                         have q63 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q4 q15 12 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q62)
                                         have q64 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10)) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q63
                                         have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q57 q58) _ q64
                                         have q67 := fun (q52 : ¬Tropic.Promo q4 true q12 (Ej 18)) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 (Ej 18) 15 rfl rfl) q52 :);
                                           have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q54) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q55 :);
                                           (Tropic.Lin.finish q4 q15 true q12 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q15 4 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))))
                                              (Tropic.Lin.plus _ _ _ _ _ q56 _ q65) 0 (@Tropic.checked q4 q15 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q12) (@And.left _ _ (Slack_growth 0))) :)
                                         have q68 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67)
                                         have q69 := @Nat.le_of_ble_eq_true (Nat.succ 0) 630000000 rfl
                                         have q70 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q12 q9) (@Iff.refl _) (Slack_gap q69)
                                         have q71 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q4 q15 4 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 (Ej 18) 15 rfl rfl) q68 (Tropic.Step.cmp_z _ _ _ _ q70) q29
                                         have q72 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 4)))))) 15 rfl rfl
                                         have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q12 15 rfl rfl) q70 q10 _ (Tropic.Mag.plus _ _ _ _ q51 _ q71) q72
                                         have q75 := fun (q1 : ¬Scale.Mod (EjS 18) (hnatCast (Params.depth (M z).toParams))) => have q28 := (fun (q18 : Tropic.Cmp q4 q19 q11 q9) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q4 q15 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) q18 q23 (Tropic.Mag.twoMark q4 (Scale.v (EjS 18))) :); have q25 := (Tropic.Mag.forceMark _ _ _ _ _
                                           (Tropic.spot_intro q4 q15 0 q11 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q20 _ q24) (@Tropic.checked q4 q15 _ 15 rfl rfl) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (@Tropic.spot_intro q4 q15 3 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (depth_mod z) (@Tropic.Step.cmp_z q4 _ _ q9 q1) q25 :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 3 _ 15 rfl rfl) q1 q10 _ q26 (@Tropic.checked q4 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :);
                                           have q30 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q4 q15 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q8 15 rfl rfl) (Tropic.Step.cost_ub _ _ q28) q23 q29 :);
                                           have q42 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q30 _ q41) :); have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) _ q42
                                           (@Tropic.checked q4 q15 _ 15 rfl rfl) :); have q45 := (Tropic.Step.cmp_z q4 (Scale.v (EjS 18)) (hnatCast (Params.depth (M z).toParams)) q9 q1 :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _
                                           (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) (depth_mod z) q45 q43 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 15 rfl rfl) _ _ q44 q1 q10 _ q46 q47 :);
                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q73) :)
                                         exact Classical.byContradiction q75)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                    let q5 := Tropic.Step.one q4
                                                                                    have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 14) q5) (@Iff.refl _) q2
                                                                                    have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 14)) (Ej 14) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                                    have q8 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 18 rfl)
                                                                                    have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 14) (Ej 18) q5) (@Iff.refl _) q8
                                                                                    let q10 := Tropic.Step.cost q4 (Scale.v (EjS 14))
                                                                                    have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                    have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v
                                                                                                                          (EjS 14))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 18) fun h => hnatCast (Params.ports (M z).toParams))
                                                                                      (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 14)))) }) 3 (Ej 18) 11 rfl rfl
                                                                                    have q13 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v
                                                                                                                          (EjS 14))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 18) fun h => hnatCast (Params.ports (M z).toParams))
                                                                                      (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 14)))) }) 1 q5 11 rfl rfl
                                                                                    have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Ej 14) (Scale.v (EjS 18)))
                                                                                    have q15 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (And.right (EjS_cmp 18)) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rightMark _ _ _ _ q14)
                                                                                    have q16 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v
                                                                                                                       (EjS 14))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 18) fun h => hnatCast (Params.ports (M z).toParams))
                                                                                      (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 14)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 11 3))))) 11 rfl rfl
                                                                                    have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q12 q9 q7 _ q15 q16
                                                                                    let q19 := Tropic.Step.two q4
                                                                                    have q22 := fun (q20 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q20)
                                                                                    have q29 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v
                                                                                                                          (EjS 14))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 18) fun h => hnatCast (Params.ports (M z).toParams))
                                                                                      (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 14)))) }) 0 q10 11 rfl rfl
                                                                                    have q30 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v
                                                                                                                          (EjS 14))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 18) fun h => hnatCast (Params.ports (M z).toParams))
                                                                                      (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 14)))) }) 2 (Scale.v (EjS 14)) 11 rfl rfl
                                                                                    have q31 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Ej 14) (Scale.v (EjS 18)))
                                                                                    have q34 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q5 _ q13 1 2
                                                                                      (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl)
                                                                                      (@Tropic.Op.subRow q4 _ _)))
                                                                                    have q35 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v
                                                                                                                          (EjS 14))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 18) fun h => hnatCast (Params.ports (M z).toParams))
                                                                                      (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 14)))) }) 6 (Tropic.Op.sub q4 2 (Scale.v (EjS 14))) 11 rfl rfl
                                                                                    have q36 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 14)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 14))) (Scale.two_le (EjS 14))
                                                                                    have q39 := fun (q33 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 14))) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                                      (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q35 q36) :);
                                                                                      (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 14)))
                                                                                                                 (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 18) fun h => hnatCast (Params.ports (M z).toParams)) (Tropic.fork q4 5
                                                                                         (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 14)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q13 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
                                                                                         (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                                    have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                                                                                    have q41 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q13 (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q19 _ _ q40 q7) (@Tropic.Mag.leftMark q4 _ _ _ q14)
                                                                                    have q47 := fun (q1 : ¬Scale.Mod (EjS 18) (hnatCast (Params.ports (M z).toParams))) => have q28 := (fun (q18 : Tropic.Cmp q4 q19 q10 q5) =>
                                                                                      have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ _ q13 q18 q22 (Tropic.Mag.twoMark q4 (Scale.v (EjS 18))) :);
                                                                                      have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q13))) _ q23 :);
                                                                                      have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ q24 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                                                      have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q13 (ports_mod z) (@Tropic.Step.cmp_z q4 _ _ q5 q1) q25 :);
                                                                                      have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q7 _ q26 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                                                                      (Tropic.Mag.finish _ _ q27 :) :); have q32 := (Tropic.Mag.weak _ _ _ q19 _ _ q29 _ _ q30 (Tropic.Step.cost_ub _ _ q28) q22 q31 :);
                                                                                      have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q13))) _
                                                                                      (Tropic.Mag.plus _ _ _ _ q32 _ q41) :); have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ q42
                                                                                      (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q13 (ports_mod z)
                                                                                      (@Tropic.Step.cmp_z q4 _ _ q5 q1) q43 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q7 _ q44
                                                                                      (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q45) :)
                                                                                    exact Classical.byContradiction q47))

/-- Guard endomorphisms for the flux request. -/
def guard : z.Guards → (z.H.V 1 ⟶ₕ z.H.V 1) :=
  z.upper.alarm z.ribbon notches rowCount

/-- Same recipe at middle chorus. -/
def shadow : z.Guards → (z.M.V 1 ⟶ₕ z.M.V 1) :=
  z.lit.alarm z.ribbon notches rowCount

lemma legal_guard : Legal z.guard := by unfold guard; exact fun I => Marquee.legal_alarm (upper z) (ribbon z) notches rowCount I

/-- Dense guard guarantee at middle chorus. -/
lemma play (U : (z.M.V 1).Sub) (level : z.M.height U.zone = 0)
    (cue : ∀ a, (z.shadow a).image U ≤ U) : z.lit.Attuned U :=
  z.lit.play z.rig level cue

end Roost
end OAI.NumberTheory.EllipticRank.Desk
