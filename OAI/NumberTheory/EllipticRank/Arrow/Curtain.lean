-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Ensemble

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire hall HX.Zone.obj

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

set_option maxHeartbeats 4000000 in
/-- Gate invariance by two applications plus dummies in a report.
Voice echo has mask error `b - pulse + s` which is OK since `b`
is bounded by posted rate through negligible error (`Sharp`). -/
theorem play_keeps (a) {u} (sharp : z.Sharp u) :
    let X := z.line m (z.mask u)
    ((z.play m a).prod (z.play m a)).image X ≤ X := by
  dsimp only
  by_cases ha : z.Valid a
  swap
  · rw [Hom.image_le_iff,z.play_invalid m ha]
    intro x _
    have h :
        (0 : z.hall m ⟶ₕ z.hall m).prod (0 : z.hall m ⟶ₕ z.hall m) = 0 := by ext; simp
    simp [h]
  have := z.instWholeHall m
  obtain ⟨b,hb,le⟩ := sharp
  apply Chime.keeps (c := z.play m a) (d := z.play m a)
  apply z.ensemble m ha ha ha ha
  intro w hw
  refine ⟨b - z.pulse w (z.mask u) + z.s, by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := pulse z w (mask z u) + (b - pulse z w (mask z u) + s z)
                                              let q3 := rate z (mask z u)
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              let q7 := q2 - q3
                                              let q8 := max q7 0
                                              let q9 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
                                              let q10 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => max (b - q3) 0) fun h => Tropic.Step.one q6)
                                                                                 (Tropic.fork q6 2 (fun h => q8) fun h => q9)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => b - pulse z w (mask z u)) fun h => pulse z w (mask z u))
                                                                                 (Tropic.fork q6 6 (fun h => b) fun h => s z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => b - pulse z w (mask z u) + s z) fun h => q2)
                                                (Tropic.fork q6 10 (fun h => q7) fun h => q3)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 q8 q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 14 (fun h => b - q3)
                                                fun h => Tropic.Op.sub q6 (max (b - q3) 0) (b - q3)))) }
                                              have q11 := Tropic.spot_intro q6 q10 4 (b - pulse z w (mask z u)) 31 rfl rfl
                                              have q12 := Tropic.spot_intro q6 q10 5 (pulse z w (mask z u)) 31 rfl rfl
                                              have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q6 q10 6 b 31 rfl rfl) (Tropic.Op.subRow q6 b (pulse z w (mask z u)))
                                              have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q6 q10 7 (s z) 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 8 _ 31 rfl rfl) rfl
                                              have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                              have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ q12 _ _ (@Tropic.spot_intro q6 q10 8 _ 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q10 9 q2 31 rfl rfl) rfl) _
                                                (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q7 _ (@Tropic.spot_intro q6 q10 10 q7 31 rfl rfl) q3 _ (@Tropic.spot_intro q6 q10 11 q3 31 rfl rfl) q2 _
                                                (@Tropic.spot_intro q6 q10 9 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)))
                                              have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 12 _ 31 rfl rfl) q7 _ (@Tropic.spot_intro q6 q10 10 q7 31 rfl rfl) q8 _
                                                (@Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) _ _
                                                (@Tropic.spot_intro q6 q10 13 _ 31 rfl rfl) q8 _ (@Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                                              have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 14 (b - q3) 31 rfl rfl) _ _ (Tropic.spot_intro q6 q10 11 q3 31 rfl rfl) _ _ (Tropic.spot_intro q6 q10 6 b 31 rfl rfl)
                                                (Tropic.Op.subRow q6 b q3)
                                              have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 15 _ 31 rfl rfl) _ _ (Tropic.spot_intro q6 q10 14
                                                (b - q3) 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 0 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                              have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                                              have q21 := Tropic.spot_intro q6 q10 13 (Tropic.Step.zero q6) 31 rfl rfl
                                              have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                              have q23 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                                              let q25 := Tropic.Step.two q6
                                              have q26 := Tropic.spot_intro q6 q10 1 (Tropic.Step.one q6) 31 rfl rfl
                                              have q28 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) _ _ q21 q8 _
                                                (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                                              have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) (s z)) (@Iff.refl _) (@And.right _ _ (@s_size z))
                                              have q52 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q10 15 _ 31 rfl rfl) (Tropic.Op.maxX q6 (b - q3) (Tropic.Step.zero q6))
                                              have q63 := Tropic.spot_intro q6 q10 0 (max (b - q3) 0) 31 rfl rfl
                                              have q64 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) (max (b - q3) 0)) (@Iff.refl _) le
                                              have q65 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
                                              have q67 := fun (q1 : ¬AlmostLE (Scale.v z.G) q2 q3) => have q32 := (fun (q31 : ¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
                                                have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) :); have q36 := (fun (q27 : ¬Tropic.Cmp q6 q25 q8 q9) =>
                                                have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) q27 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 13))
                                                (Tropic.Lin.ofGood _ _ false q8 false _ _ q21 rfl) (Tropic.Pack.spot (Nat.pow 31 3)) q29 :); (Tropic.Lin.finish q6 q10 false q8 false (Tropic.Pack.spot (Nat.pow 31 2))
                                                (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 13)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q30) 0
                                                (@Tropic.checked q6 q10 _ 31 rfl rfl) q34 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _
                                                (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q41 := (fun
                                                (q24 : Tropic.Cmp q6 q25 q9 (s z)) => have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q25 q8 _
                                                (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) q9 _ (Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) (Classical.byContradiction q36) q34 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q25 q9 _
                                                (Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 (s z) 31 rfl rfl) q24 q37 (@Tropic.Mag.twoMark q6 _))) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q10 7 (s z) 31 rfl rfl) _ _ q26 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@s_size z))) (Tropic.Step.cmp_link _ _ _ _ q24 q37) _ q39
                                                (@Tropic.checked q6 q10 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 7 (s z) 31 rfl rfl) q41 :);
                                                have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 13)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.ofZero _ _ true q9 _ q20) _ q43 :); have q48 := (fun (q45 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => have q46 := (Tropic.Op.maxComp q6 q7
                                                (Tropic.Step.zero q6) q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 q46 :) :); have q49 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q48) :);
                                                have q50 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q6 q10 12 _ 31 rfl rfl) q49 :); have q58 := (fun (q55 : Tropic.Good q6 true true q9) =>
                                                have q56 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6)) q55 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 q56 :) :); have q60 := (fun
                                                (q4 : ¬Tropic.Promo q6 true q9 (max (b - q3) 0)) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q10 0 _ 31 rfl rfl) q4 :); have q53 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q51 (Tropic.Pack.spot (Nat.pow 31 15)) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 31 12))) q50 _ q53 :); (Tropic.Lin.finish q6 q10 true q9 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q6 _ 3 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 10)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 13)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 11)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 14)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.spot (Nat.pow 31 15)))))
                                                (Tropic.Lin.plus _ _ _ _ _ q44 _ q54) 0 (@Tropic.checked q6 q10 _ 31 rfl rfl) q58 :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :);
                                                have q62 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q25 q8 _ (Tropic.spot_intro q6 q10 2 q8 31 rfl rfl) q9 _
                                                (Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) (Classical.byContradiction q36) q34 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q25 q9 _ (Tropic.spot_intro q6 q10 3 q9 31 rfl rfl) _ _
                                                (@Tropic.spot_intro q6 q10 0 _ 31 rfl rfl) q61 q37 (@Tropic.Mag.twoMark q6 _))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q26 q64
                                                (Tropic.Step.cmp_link _ q25 _ _ q61 q37) _ q62 q65 :); (Tropic.Mag.finish _ _ q66 :)
                                              exact Classical.byContradiction q67), ?_⟩
  (suffices q0 : ∀ (P : Production) (a : Housing.Stock.Table P.stock), Housing.Gate P.stock a → ∀ {u : P.U} (b : ℝ), Theater.Limit (Program.script P.toProgram).toTheater (Production.shard P)
     ((Program.script P.toProgram).item u) b → ∀ (w : Oracle.World), FQ.Frame.Good
     (Production.frame P) w → Lyric.Echo { ua := LinearMap.fst (Grid.𝕜 (Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)).Sig (Scenery.Stereo P.toScenery (Production.shard P)).Sig, ub := LinearMap.snd (Grid.𝕜
                                             (Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)).Sig (Scenery.Stereo P.toScenery (Production.shard P)).Sig, a := LinearMap.inl (Grid.𝕜 (Production.frame P).g)
                                             (Scenery.Stereo P.toScenery (Production.shard P)).Sig (Scenery.Stereo P.toScenery (Production.shard P)).Sig, b := LinearMap.inr (Grid.𝕜 (Production.frame P).g) (Scenery.Stereo P.toScenery
                                             (Production.shard P)).Sig (Scenery.Stereo P.toScenery (Production.shard P)).Sig } (Production.db P w) (b - Db.rate (Production.db P w) (Script.Mark.mask (some u)) + P.dial.s) (Script.Mark.mask
     (some u)) (Script.Mark.mask (some u)) (Script.Mark.gate a) (Script.Mark.gate a) (Script.Mark.gate a) (Script.Mark.gate a) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q11 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
      let q12 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11
      let q41 := input z
      have q47 := tune._proof_1 z
      let q48 := hall z m
      have q49 := FQ.Input.instLightGMarks q41
      have q50 := @FQ.Input.tune._proof_1 q41 m.C q48 (Chime.mask q48)
      let q54 : (FQ.Input.Reg q41) := q48.wire
      let q56 : (FQ.Input.Reg q41) := q48.wire
      let q58 : (FQ.Input.Reg q41) := (Du q48).wire
      let q59 := FQ.Input.Map q41 q58 q54
      let q63 : (FQ.Input.Reg q41) := (Du q48).wire
      let q74 := FQ.Input.Map q41 q54 q58
      let q84 := mask z u
      let q85 := pulse z w q84
      let q86 := b - q85
      let q98 := q86 + s z
      have q126 := fun (q1 : ShelfModel.Stage) => have q124 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q122 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q7 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q5.run i)).dial.toEnv) (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (stock._proof_1 z) _ q7 :); have q13 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q12 q11 (stock z) (fun i => ⟨PUnit.unit, (q2 (q5.run i)).dial.toEnv⟩) (fun i => (q2
        (q5.run i)).stock) q9 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q13 :); have q121 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q5.run
        (q15.run i))).stock) (q17 : Rep q15.stage a q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q5.run (q15.run i))).dial.toEnv)
        (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ q4 _ z.p _
        (Rep.reidx q3 q5) q15))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q19 :); have q21 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q12 q11 (stock z) (fun i => ⟨PUnit.unit, (q2
        (q5.run (q15.run i))).dial.toEnv⟩) (fun i => (q2 (q5.run (q15.run i))).stock) q18 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.readType
        ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q12 q11 (stock z))) _ a _ q16 q21 q17 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q22 :); have q120 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q5.run (q15.run (q24.run i)))).stock (q16
        (q24.run i))) => have q118 := (fun (q26 : Reidx q24.stage) (q27 : (i : ShelfModel.Sample) → (q2 (q5.run (q15.run (q24.run (q26.run i))))).U) (q28 : Rep q26.stage u q27) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q15) q24) q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q15.run (q24.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (U z) _ u _ q27 q32 q28 :); have q116 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q26.stage b q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ b _ q29 q33 q30 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Theater.Limit (Program.script ρ.1.1.2.toProgram).toTheater (Production.shard ρ.1.1.2)
        ((Program.script ρ.1.1.2.toProgram).item ρ.1.2) ρ.2) _ _ q34 :); have q115 := (fun (q36 : Reidx q26.stage) (q37 : ∀ (i : ShelfModel.Sample), Theater.Limit (Program.script (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run i)))))).toProgram).toTheater (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run i))))))) ((Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run i)))))).toProgram).item (q27 (q36.run i))) (q29
        (q36.run i))) => have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.p _ q31 q36)) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q41.f _ (fun i => Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run i))))))) (@Transfer.Prog.models_empty q36.stage) q40 :);
        have q113 := (fun (q38 : ShelfModel.Sample → Oracle.World) (q39 : Rep q36.stage w q38) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q38 q42 q39 :); have q44 := (Transfer.Prog.tr_readProp _
        (fun ρ => FQ.Frame.Good ρ.1.2 ρ.2) _ _ q43 :); have q112 := (fun (q45 : Reidx q36.stage) (q46 : ∀ (i : ShelfModel.Sample), FQ.Frame.Good (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q38
        (q45.run i))) => have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ q31 q36) q45)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q41.f _ (fun i => Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))
        (@Transfer.Prog.models_empty q45.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q31 q36) q45)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes q41) _ q54.val _ (fun i => Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) q52 q53 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_6 q41 q56 q56) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52 q53) q53) :); have q60 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape.Hom
        (Shape.prod ρ.2 ρ.2) ρ.2) q59 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) (FQ.Input.shapes q41) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q54.val)
        ((Chime.mask q48).ua) (fun i => ⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) q55 q57 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_7 q41 q56 q56) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52 q53) q53) :); have q62 := (@Transfer.Prog.models_push q45.stage ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom
        (Shape.prod ρ.2 ρ.2) ρ.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) q59 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) (FQ.Input.shapes q41) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q54.val) (Chime.mask q48).ua) ((Chime.mask q48).ub) (fun i =>
        ⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig⟩) (fun i => LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) q60 q61 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q41 q56.val q56.val) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52 q53) q53) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes q41) _ q63.val _ (fun i => Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q52 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
        (FQ.Input.shapes q41) _ q56.val _ (fun i => Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) q65 q53 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.instZeroElMap._proof_1 q41 q63 q56) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) q59 _ ((Chime.mask q48).uc) _
        (fun i => 0) q62 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.instZeroElMap._proof_1 q41 q56 q56) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52 q53) q53) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) (FQ.Input.Map q41 q54 q54) _ ((Chime.mask q48).ac) _ (fun i => 0) q68 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
        (FQ.Input.instZeroElMap._proof_1 q41 q63 q63) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q65 q64) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)
        (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)) (FQ.Input.Map q41 q58 q58) _ ((Chime.mask q48).x) _ (fun i => 0) q70 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_8 q41 q56 q56) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52 q53) q53) :); have q75 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom
        (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) × Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)) (fun ρ => Shape.Hom ρ.1.1.1.1.1.2
        (Shape.prod ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2)) q74 (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom
        (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)) (FQ.Input.Map q41 q58 q58) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) (FQ.Input.Map q41 q54 q54) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) (fun ρ =>
        Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) q59 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) q59
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) q59 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) (FQ.Input.shapes q41)
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q54.val) (Chime.mask q48).ua) (Chime.mask q48).ub) (Chime.mask q48).uc) (Chime.mask q48).ac) (Chime.mask q48).x) ((Chime.mask q48).a)
        (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig⟩, LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig⟩, 0⟩, 0⟩, 0⟩) (fun i => LinearMap.inl (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) q72 q73 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
        (FQ.Input.knobs._proof_9 q41 q56 q56) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52 q53) q53) :); have q77 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom
        (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) × Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)) × Shape.Hom ρ.1.1.1.1.1.2 (Shape.prod ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2))
        (fun ρ => Shape.Hom ρ.1.1.1.1.1.1.2 (Shape.prod ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2)) q74 (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom
        (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) × Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)) (fun ρ =>
        Shape.Hom ρ.1.1.1.1.1.2 (Shape.prod ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2)) q74 (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom
        (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2))
        (FQ.Input.Map q41 q58 q58) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom
        (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) (FQ.Input.Map q41 q54 q54) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom
        (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) q59 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom
        (Shape.prod ρ.2 ρ.2) ρ.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) q59 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) (FQ.Input.shapes q41) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q54.val) (Chime.mask q48).ua) (Chime.mask q48).ub)
        (Chime.mask q48).uc) (Chime.mask q48).ac) (Chime.mask q48).x) (Chime.mask q48).a) ((Chime.mask q48).b) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Scenery.Stereo
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig⟩, LinearMap.snd (Grid.𝕜 (Production.frame (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))).Sig⟩, 0⟩, 0⟩, 0⟩, LinearMap.inl (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig⟩) (fun i => LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) q75 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.instZeroElMap._proof_1 q41 q56 q63) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q52 q53) q64) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.1.1.1.1.2
        (Shape.prod ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)) q74 _ ((Chime.mask q48).c) _ (fun i => 0) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.1.1.1.1.1.2
        (Shape.prod ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.1.2)) q74 _ ((Chime.mask q48).d) _ (fun i => 0) q79 q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q31 q36) q45) :); have q82 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Production) (fun ρ => Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (Tune z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (tune z m (Chime.mask q48)) (fun i => ⟨PUnit.unit, q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))⟩) (fun i => { ua := LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                  (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                  (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig, ub := LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run
                                                  (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
                                                  (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
                                                  (q36.run (q45.run i))))))))).Sig, a := LinearMap.inl (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run
                                                  (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run
                                                  (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig, b := LinearMap.inr (Grid.𝕜 (Production.frame (q2
                                                  (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run
                                                  (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
                                                  (q24.run (q26.run (q36.run (q45.run i))))))))).Sig }) q81 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q80) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Oracle.World) Oracle.Worlds _ w _ (fun i => q38 (q45.run i)) q82 (Rep.reidx q39 q45) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ (fun i => q29 (q36.run (q45.run i)))
        (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q30 q36) q45) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (mask._proof_1 z u) _ (@Transfer.Prog.models_push _ _ _ _ _ u _ _ q81 (@Rep.reidx _ _ _ u _
        (@Rep.reidx _ _ _ u q27 q28 q36) q45)) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ (fun i => q38 (q45.run i)) q81 (Rep.reidx q39 q45) :); have q90 := (@Transfer.Prog.models_push q45.stage
        ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun ρ => Script.Mark (Program.script ρ.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Oracle.World) Oracle.Worlds
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) w) q84 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))⟩, q38 (q45.run i)⟩) (fun i => Script.Mark.mask (some (q27
        (q36.run (q45.run i))))) q89 q88 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (pulse._proof_1 z w q84) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q85 _ (fun i => Db.rate (Production.db (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))) (q38 (q45.run i))) (Script.Mark.mask (some (q27 (q36.run (q45.run i)))))) q87 q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubHy._proof_1 ℝ Real.instSub b q85) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q86 _ (fun i => q29 (q36.run (q45.run i)) - Db.rate (Production.db (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))) (q38 (q45.run i))) (Script.Mark.mask (some (q27 (q36.run (q45.run i)))))) (@Transfer.Prog.models_empty q45.stage) q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (s._proof_1 z) _ q81 :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (s z) _ (fun i => (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).dial.s) q94 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd q86 (s z)) _ q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q98 _ (fun i => q29 (q36.run (q45.run i)) - Db.rate (Production.db (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))) (q38 (q45.run i))) (Script.Mark.mask (some (q27 (q36.run (q45.run i))))) + (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).dial.s) q83 q97 :);
        have q100 := (@Transfer.Prog.models_push q45.stage ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) (fun ρ => Script.Mark
        (Program.script ρ.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (Tune z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (tune z m (Chime.mask q48))) w) q98) q84 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))⟩, { ua := LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                          (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                          (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig, ub := LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run
                                                          (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run
                                                          (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run
                                                          (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig, a := LinearMap.inl (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g)
                                                          (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig
                                                          (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                          (q45.run i))))))))).Sig, b := LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run
                                                          (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run
                                                          (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig }⟩, q38 (q45.run i)⟩, q29 (q36.run
        (q45.run i)) - Db.rate (Production.db (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))) (q38 (q45.run i))) (Script.Mark.mask (some (q27 (q36.run (q45.run i))))) + (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).dial.s⟩) (fun i => Script.Mark.mask (some (q27 (q36.run (q45.run i))))) q99 q88 :); have q101 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) (fun ρ => Script.Mark (Program.script ρ.1.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) (fun ρ => Script.Mark (Program.script ρ.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push
        ((_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (Tune z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (tune z m (Chime.mask q48))) w) q98) q84) q84 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))⟩, { ua := LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
                               (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
                               (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig, ub := LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2
                               (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run
                               (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig, a := LinearMap.inl (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run
                               (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                               (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                               (q45.run i))))))))).Sig, b := LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                               (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
                               (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig }⟩, q38 (q45.run i)⟩, q29 (q36.run (q45.run i)) - Db.rate (Production.db (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))) (q38 (q45.run i))) (Script.Mark.mask (some (q27 (q36.run (q45.run i))))) + (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).dial.s⟩, Script.Mark.mask (some (q27 (q36.run (q45.run i))))⟩)
        (fun i => Script.Mark.mask (some (q27 (q36.run (q45.run i))))) q100 q88 :); have q102 := (Rep.reidx (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q16 q17 q24) q26) q36) q45 :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.2.stock) (Table z) _ a _ (fun i => q16 (q24.run (q26.run (q36.run (q45.run i))))) q101 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
        Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) (Table z) _ a _ (fun i => q16 (q24.run (q26.run (q36.run (q45.run i))))) q103 q102 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.1.2.stock)
        (Table z) _ a _ (fun i => q16 (q24.run (q26.run (q36.run (q45.run i))))) q104 q102 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.1.1.2.stock) (Table z) _ a _ (fun i => q16 (q24.run
        (q26.run (q36.run (q45.run i))))) q105 q102 :); have q107 := (@Transfer.Prog.tr_readProp q45.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery
        (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark
        (Program.script ρ.1.1.1.1.2.toProgram)) × Housing.Stock.Table ρ.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.1.1.2.stock)
        (fun ρ => Lyric.Echo ρ.1.1.1.1.1.1.1.1.2 (Production.db ρ.1.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 (Script.Mark.gate ρ.1.1.1.2) (Script.Mark.gate ρ.1.1.2) (Script.Mark.gate ρ.1.2)
        (Script.Mark.gate ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark
        (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark (Program.script ρ.1.1.1.1.2.toProgram)) × Housing.Stock.Table ρ.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.1.2.stock)
        (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.1.1.2.stock) (Table z) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery
        (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark
        (Program.script ρ.1.1.1.1.2.toProgram)) × Housing.Stock.Table ρ.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.1.2.stock) (Table z) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark
        (Program.script ρ.1.1.1.1.2.toProgram)) × Housing.Stock.Table ρ.1.1.1.1.1.2.stock) (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) (Table z) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark (Program.script ρ.1.1.1.1.2.toProgram)) (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.2.stock)
        (Table z) (Transfer.Prog.push ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) (fun ρ =>
        Script.Mark (Program.script ρ.1.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) (fun ρ => Script.Mark
        (Program.script ρ.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (Tune z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (tune z m (Chime.mask q48))) w) q98) q84) q84) a) a) a) a) (fun i =>
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))⟩, { ua := LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2
                                                                                                    (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                                                                    (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
                                                                                                    (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig, ub := LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run
                                                                                                    (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
                                                                                                    (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run
                                                                                                    (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                                                                    (q45.run i))))))))).Sig, a := LinearMap.inl (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g)
                                                                                                    (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
                                                                                                    (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
                                                                                                    (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig, b := LinearMap.inr (Grid.𝕜 (Production.frame (q2
                                                                                                    (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                                                                    (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2
                                                                                                    (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
                                                                                                    (q45.run i))))))))).Sig }⟩, q38 (q45.run i)⟩, q29 (q36.run (q45.run i)) - Db.rate (Production.db (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))) (q38 (q45.run i))) (Script.Mark.mask (some (q27 (q36.run (q45.run i))))) + (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).dial.s⟩, Script.Mark.mask (some (q27 (q36.run
        (q45.run i))))⟩, Script.Mark.mask (some (q27 (q36.run (q45.run i))))⟩, q16 (q24.run (q26.run (q36.run (q45.run i))))⟩, q16 (q24.run (q26.run (q36.run (q45.run i))))⟩, q16 (q24.run (q26.run (q36.run (q45.run i))))⟩, q16 (q24.run
        (q26.run (q36.run (q45.run i))))⟩) q106 :); have q110 := (fun (q108 : ShelfModel.Sample) => q0 _ _ (q25 (q26.run (q36.run (q45.run q108)))) _ (q37 (q45.run q108)) _ (q46 q108) :); have q111 := (Transfer.finish (Echo z w (tune z m
        (Chime.mask q48)) q84 q84 a a a a q98) _ q107 q110 :); (Transfer.doneBase q45.stage _ q111 :) :); (Transfer.dischargeProof _ _ _ hw _ q44 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q36.stage Type Oracle.World) q113 :) :); (Transfer.dischargeProof _ _ _ hb _ q35 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type ℝ) q116 :) :); (Transfer.discharge _ _ (U z) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q15) q24))) q118 :) :);
        (Transfer.dischargeProof _ _ _ ha _ q23 q120 :) :); (Transfer.discharge _ _ (Table z) _ _ q14 q121 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q122 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q124 :)
      exact Transfer.doneClose _ _ q126); clear a u ha b hb le w hw; intro P a ha u b hb w hw)
  exact (P.voice hw).keeps a ha u b hb

set_option maxHeartbeats 600000 in
set_option maxHeartbeats 4000000 in
private theorem plain_fee {u b a} (hb : z.Limit u b) (ha : z.Admits a)
    {w} (hw : z.input.Good w) :
    let n := z.note (z.mask u)
    z.input.feeMap (z.input.prodOre n n) (Chime.twice (z.hall m) (z.slot a)) w ≤
      b + z.s := by
  dsimp only
  (suffices q0 : ∀ (P : Production), ∀ {x12 : Housing.Stock.Scalar P.stock}, (Housing.Scalar P.stock x12) → ∀ {x14 : P.U}, ∀ {x15 : ℝ}, (Theater.Limit (Program.script P.toProgram).toTheater (Production.shard P)
     ((Program.script P.toProgram).item x14) x15) → ∀ {x17 : Oracle.World}, (FQ.Frame.Good (Production.frame P) x17) → @LE.le ℝ _ (@FQ.Frame.feeMap (Production.frame P) (Shape.prod (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Bundle.prod (Script.note (Program.script P.toProgram) (Production.shard P) (Script.Mark.mask (some x14))) (Script.note (Program.script P.toProgram)
     (Production.shard P) (Script.Mark.mask (some x14)))) (@HAdd.hAdd (@Shape.Hom ((Production.frame P).g) (Shape.prod (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))
     (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))
     (@Shape.Hom ((Production.frame P).g) (Shape.prod (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P))
     (Scenery.Stereo P.toScenery (Production.shard P)))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.Hom ((Production.frame P).g) (Shape.prod (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) _ (@LinearMap.snd (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) _
     (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P))
     (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@Shape.mod
     ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@LinearMap.comp (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g)
     (Shape.prod (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P))))) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.Sig ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) _ _ _ (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@Shape.add ((Production.frame P).g)
     (Shape.prod (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P)))))) (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add
     ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P))))) (@Shape.mod ((Production.frame P).g) (Shape.prod (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))
     (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜
     (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (@FQ.Input.knobs._proof_2 (@Sigma.mk ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2)
     (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (@Sigma.mk ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, Shape.prod
     (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P)))⟩, Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))⟩, Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P))⟩) (@LinearMap.prod (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))
     ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _ (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))))
     ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (@LinearMap.comp (Grid.𝕜 (Production.frame P).g)
     (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))
     ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _ _ _ (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))))
     ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (RingHom.id (Grid.𝕜 (Production.frame P).g))
     (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (@FQ.Input.knobs._proof_2 (@Sigma.mk
     ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (⟨⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, Stage.slotMul
     (Scenery.stage P.toScenery) (Production.shard P) x12⟩) (@LinearMap.fst (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _
     ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) ((Scenery.Stereo P.toScenery
     (Production.shard P)).mod)))) (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) x12) (@LinearMap.fst (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery
     (Production.shard P)).Sig) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod)
     ((Scenery.Stereo P.toScenery (Production.shard P)).mod))) (@LinearMap.comp (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _ _ _
     (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery
     (Production.shard P)).add.toAddCommMonoid) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) ((Scenery.Stereo P.toScenery
     (Production.shard P)).mod) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g))
     (@FQ.Input.knobs._proof_2 (@Sigma.mk ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2)
     (⟨⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, Scenery.Stereo P.toScenery
     (Production.shard P)⟩, Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) x12⟩) (@LinearMap.snd (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery
     (Production.shard P)).Sig) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod)
     ((Scenery.Stereo P.toScenery (Production.shard P)).mod)))) (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) x12) (@LinearMap.snd (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig)
     ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery
     (Production.shard P)).mod) ((Scenery.Stereo P.toScenery (Production.shard P)).mod))))) (@LinearMap.fst (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P))
     (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) _ (@AddCommGroup.toAddCommMonoid
     (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@Shape.mod ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P))))))) (@LinearMap.prod (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))
     ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _ (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))))
     ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (@LinearMap.comp (Grid.𝕜 (Production.frame P).g)
     (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))
     ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _ _ _ (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))))
     ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (RingHom.id (Grid.𝕜 (Production.frame P).g))
     (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (@FQ.Input.knobs._proof_2 (@Sigma.mk
     ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (⟨⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, Stage.slotMul
     (Scenery.stage P.toScenery) (Production.shard P) x12⟩) (@LinearMap.fst (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _
     ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) ((Scenery.Stereo P.toScenery
     (Production.shard P)).mod)))) (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) x12) (@LinearMap.fst (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery
     (Production.shard P)).Sig) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod)
     ((Scenery.Stereo P.toScenery (Production.shard P)).mod))) (@LinearMap.comp (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _ _ _
     (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery
     (Production.shard P)).add.toAddCommMonoid) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) ((Scenery.Stereo P.toScenery
     (Production.shard P)).mod) ((Scenery.Stereo P.toScenery (Production.shard P)).mod) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g))
     (@FQ.Input.knobs._proof_2 (@Sigma.mk ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2)
     (⟨⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))⟩, Scenery.Stereo P.toScenery (Production.shard P)⟩, Scenery.Stereo P.toScenery
     (Production.shard P)⟩, Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) x12⟩) (@LinearMap.snd (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) ((Scenery.Stereo P.toScenery
     (Production.shard P)).Sig) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).mod)
     ((Scenery.Stereo P.toScenery (Production.shard P)).mod)))) (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) x12) (@LinearMap.snd (Grid.𝕜 (Production.frame P).g) ((Scenery.Stereo P.toScenery (Production.shard P)).Sig)
     ((Scenery.Stereo P.toScenery (Production.shard P)).Sig) _ ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery (Production.shard P)).add.toAddCommMonoid) ((Scenery.Stereo P.toScenery
     (Production.shard P)).mod) ((Scenery.Stereo P.toScenery (Production.shard P)).mod)))) (@LinearMap.fst (Grid.𝕜 (Production.frame P).g) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P))
     (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) _ (@AddCommGroup.toAddCommMonoid
     (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery
     (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@AddCommGroup.toAddCommMonoid (@Shape.Sig ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P)))) (@Shape.add ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))))) (@Shape.mod ((Production.frame P).g) (Shape.prod
     (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))) (@Shape.mod ((Production.frame P).g) (Shape.prod (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
     (Production.shard P))))))) x17) (x15 + P.dial.s) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q11 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
      let q12 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11
      let q41 := input z
      let q47 := pairWire z
      let q48 := FQ.Input.pair q41 q47 q47
      let q49 := padWire z
      let q50 := note z (mask z u)
      let q51 := FQ.Input.prodOre q41 q50 q50
      have q52 := FQ.Input.instLightGMarks q41
      let q53 := slot z a
      let q54 := Chime.twice (hall z m) q53
      let q55 := FQ.Input.feeMap q41 q51 q54
      have q56 := @FQ.Input.feeMap._proof_1 ((q41 : FQ.Input) :) ((q48 : (FQ.Input.Reg q41)) :) (((Knobs.prod q49 q49) : ((FQ.Input.knobs q41).Wire)) :) ((q51 : (NSA.Obj.El (FQ.Input.Ore q41 q48))) :) ((q54 : (AW (Du (Du (hall z m))) (Du
        (hall z m)))) :)
      let q59 := FQ.Input.shapes q41
      let q60 := q47.val
      let q61 := q49.val
      let q82 : (FQ.Input.Reg q41) := (Du (Du (hall z m))).wire
      let q83 : (FQ.Input.Reg q41) := (Du (hall z m)).wire
      let q84 : (FQ.Input.Reg q41) := (hall z m).wire
      let q85 : (FQ.Input.Reg q41) := @Knobs.prod (@Sig.toKnobs z.G (FQ.Input.sig q41)) q84 q84
      let q86 := Knobs.Arr.prod q53 q53
      let q87 : ((FQ.Input.sig q41).Arr q82 q85) := Knobs.Arr.comp q86 Chime.fst
      have q88 := FQ.Input.instAddElMap._proof_1 ((q41 : FQ.Input) :) ((q82 : ((FQ.Input.sig q41).Wire)) :) ((q83 : ((FQ.Input.sig q41).Wire)) :) ((Chime.snd : (AW (Du (Du (hall z m))) (Du (hall z m)))) :)
        ((q87 : ((FQ.Input.sig q41).Arr q82 q85)) :)
      let q89 := q83.val
      let q97 := FQ.Input.Map q41 q82 q83
      have q99 := @FQ.Input.knobs._proof_3 ((q41 : FQ.Input) :) ((q82 : ((FQ.Input.sig q41).Wire)) :) ((q85 : ((FQ.Input.sig q41).Wire)) :) ((q85 : ((FQ.Input.sig q41).Wire)) :) ((q86 : ((FQ.Input.sig q41).Arr q85 q85)) :) ((Chime.fst : (AW
        (Du (Du (hall z m))) (Du (hall z m)))) :)
      let q100 := @Knobs.fst ((FQ.Input.sig q41).toKnobs) q84 q84
      let q101 := Knobs.Arr.comp q53 q100
      let q102 := @Knobs.snd ((FQ.Input.sig q41).toKnobs) q84 q84
      let q103 := Knobs.Arr.comp q53 q102
      have q104 := @FQ.Input.knobs._proof_5 q41 q84 q84 q85 q101 q103
      have q105 := @FQ.Input.knobs._proof_3 q41 q85 q84 q84 q53 q100
      let q114 := FQ.Input.Map q41 q85 q84
      have q117 := @FQ.Input.knobs._proof_3 q41 q85 q84 q84 q53 q102
      have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q154 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q7 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q5.run i)).dial.toEnv) (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (stock._proof_1 z) _ q7 :); have q13 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q12 q11 (stock z) (fun i => ⟨PUnit.unit, (q2 (q5.run i)).dial.toEnv⟩) (fun i => (q2
        (q5.run i)).stock) q9 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q13 :); have q153 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q5.run
        (q15.run i))).stock) (q17 : Rep q15.stage a q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q5.run (q15.run i))).dial.toEnv)
        (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ q4 _ z.p _
        (Rep.reidx q3 q5) q15))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q19 :); have q21 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q12 q11 (stock z) (fun i => ⟨PUnit.unit, (q2
        (q5.run (q15.run i))).dial.toEnv⟩) (fun i => (q2 (q5.run (q15.run i))).stock) q18 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) (Transfer.Prog.readType
        ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q12 q11 (stock z))) _ a _ q16 q21 q17 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q22 :); have q152 := (fun (q24 : Reidx q15.stage) (q25 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q5.run (q15.run (q24.run i)))).stock (q16
        (q24.run i))) => have q150 := (fun (q26 : Reidx q24.stage) (q27 : (i : ShelfModel.Sample) → (q2 (q5.run (q15.run (q24.run (q26.run i))))).U) (q28 : Rep q26.stage u q27) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q15) q24) q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q15.run (q24.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (U z) _ u _ q27 q32 q28 :); have q148 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q26.stage b q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ b _ q29 q33 q30 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Theater.Limit (Program.script ρ.1.1.2.toProgram).toTheater (Production.shard ρ.1.1.2)
        ((Program.script ρ.1.1.2.toProgram).item ρ.1.2) ρ.2) _ _ q34 :); have q147 := (fun (q36 : Reidx q26.stage) (q37 : ∀ (i : ShelfModel.Sample), Theater.Limit (Program.script (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run i)))))).toProgram).toTheater (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run i))))))) ((Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run i)))))).toProgram).item (q27 (q36.run i))) (q29
        (q36.run i))) => have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.p _ q31 q36)) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q41.f _ (fun i => Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run i))))))) (@Transfer.Prog.models_empty q36.stage) q40 :);
        have q145 := (fun (q38 : ShelfModel.Sample → Oracle.World) (q39 : Rep q36.stage w q38) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q38 q42 q39 :); have q44 := (Transfer.Prog.tr_readProp _
        (fun ρ => FQ.Frame.Good ρ.1.2 ρ.2) _ _ q43 :); have q144 := (fun (q45 : Reidx q36.stage) (q46 : ∀ (i : ShelfModel.Sample), FQ.Frame.Good (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q38
        (q45.run i))) => have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ q31 q36) q45)) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q41.f _ (fun i => Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))
        (@Transfer.Prog.models_empty q45.stage) q57 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q31 q36) q45)) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q59 _ q61 _ (fun i => Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) q58 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q59 _ q61 _ (fun i => Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) q63 q62 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (FQ.Input.pairShape._proof_1 q41 q61 q61) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q59 _ q60 _ (fun i => Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q58 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q59 _ q60 _ (fun i => Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q66 q65 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q41 q60 q60) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q59 _ q48.val _ (fun i => Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) q58 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q59 _ (@Subtype.val (NSA.Obj.El q59)
        (fun (a : NSA.Obj.El q59) => FQ.Input.Active q41 a) (@Knobs.prod (FQ.Input.knobs q41) q49 q49)) _ (fun i => Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))) q69 q65 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q31 q36) q45) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (U z) _ u _ (fun i => q27 (q36.run (q45.run i))) q71 (Rep.reidx (@Rep.reidx _ _ _ u q27 q28 q36) q45) :);
        have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (mask._proof_1 z u) _ q72 :); have q74 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (mask z u) (fun i => ⟨PUnit.unit, q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))⟩) (fun i => Script.Mark.mask (some (q27 (q36.run
        (q45.run i))))) q71 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@note._proof_1 _ qi1 (mask z u)) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q59 _ q47.val _ (fun i => Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q58 q65 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q59 _ q47.val _ (fun i =>
        Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q76 q65 :); have q78 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (FQ.Input.Ore q41 q47) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59
        (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q60) q60) q50 (fun i => ⟨⟨⟨PUnit.unit, Production.frame (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩, Shape.prod (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩) (fun i => Script.note (Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toProgram)
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i)))))) q77 q75 :); have q79 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (FQ.Input.Ore q41 q47) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (FQ.Input.Ore q41 q47) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59
        (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q60) q60) q50) q50 (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩, Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩, Script.note (Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toProgram)
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i)))))⟩) (fun i => Script.note (Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toProgram) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i)))))) q78 q75 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
        (@FQ.Input.prodOre._proof_2 q41 q47 q47 q50 q50) _ q79 :); have q81 := (@Transfer.Prog.models_push q45.stage ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2)
        (FQ.Input.Ore q41 q48) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => FQ.Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) => Shape ρ.1.2.g) q59 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) (@Subtype.val (NSA.Obj.El q59) (fun (a : NSA.Obj.El q59) =>
        FQ.Input.Active q41 a) q48)) (@Subtype.val (NSA.Obj.El q59) (fun (a : NSA.Obj.El q59) => FQ.Input.Active q41 a) (@Knobs.prod (FQ.Input.knobs q41) q49 q49))) q51 (fun i => ⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))⟩, Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))))⟩) (fun i => Bundle.prod (Script.note (Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toProgram) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i)))))) (Script.note (Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toProgram) (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i))))))) q70 q80 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q41 q84.val q84.val) _
        (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ q58 q62) q62) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q59 _ q89 _ (fun i => Shape.prod (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q58 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q59 _ q89 _ (fun i => Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q91 q90 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
        (FQ.Input.pairShape._proof_1 q41 q89 q89) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q59 _ q82.val _ (fun i => Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) q58 q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q59 _ q83.val _ (fun i => Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))) q94 q90 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_7 q41 q83 q83) _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ q58 q90) q90) :);
        have q98 := (@Transfer.Prog.models_push ((q45.stage : ShelfModel.Stage) :) ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (((fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) : ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g → Type)) :) ((q97 : Obj) :) (((Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59
        (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q82.val) q89) : (Transfer.Prog.Env
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g))) :) ((Chime.snd : (AW (Du (Du (hall z m))) (Du (hall z m)))) :) (((fun i => ⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))⟩, Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))⟩) : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)) :) (((fun i => LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig) : ((i : ShelfModel.Sample) → (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))).Sig × (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig →ₗ[Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))).g] (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig)) :) q95 q96 :); have q106 := (Rep.reidx
        (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q16 q17 q24) q26) q36) q45 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2.stock) (Scalar z) _ a _ (fun i => q16 (q24.run (q26.run
        (q36.run (q45.run i))))) q71 q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 _ qi1 a) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q59 _ q85.val _ (fun i => Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q58 q90 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q59 _ q84.val _ (fun i =>
        Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) q109 q62 :); have q111 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.1.2.g) q59 _ q84.val _ (fun i => Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))) q110 q62 :); have q112 := (@Transfer.Prog.models_push q45.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2)
        (FQ.Input.Map q41 q84 q84) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ =>
        Shape ρ.1.2.g) q59 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q85.val) q84.val) q84.val) q53 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, Scenery.Stereo (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i)))))) q111 q108 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
        (FQ.Input.knobs._proof_6 q41 q84 q84) _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ q58 q62) q62) :); have q115 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q114 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (FQ.Input.Map q41 q84 q84) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q85.val) q84.val) q84.val) q53) q100 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩, Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery)
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i)))))⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) q112 q113 :); have q116 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q114 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
        (fun ρ => Shape ρ.1.1.2.g) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q85.val) q84.val) q84.val) q101 (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) q111 (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q115) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
        (FQ.Input.knobs._proof_7 q41 q84 q84) _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ q58 q62) q62) :); have q119 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q114 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (FQ.Input.Map q41 q84 q84) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q85.val) q84.val) q84.val) q53) q102 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩, Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery)
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i)))))⟩) (fun i => LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) q112 q118 :); have q120 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q114 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q114 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
        (fun ρ => Shape ρ.1.1.2.g) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q85.val) q84.val) q84.val) q101) q103 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))⟩, Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) q116
        (Transfer.Prog.rep_read _ _ _ _ _ q117 _ q119) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q59 _ q85.val _ (fun i => Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q94 q90 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q59 _ q85.val _ (fun i => Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) q121 q90 :); have q123 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (FQ.Input.Map q41 q85 q85) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q82.val) q85.val) q85.val) q86 (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩) (fun i => LinearMap.prod (Stage.slotMul
        (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run
        (q45.run i))))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))).Sig) (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig)) q122 (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q120) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
        (FQ.Input.knobs._proof_6 q41 q83 q83) _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q59 _ _ _ _ q58 q90) q90) :); have q125 := (@Transfer.Prog.models_push ((q45.stage : ShelfModel.Stage) :)
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (((fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) : ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2 → Type)) :) (((FQ.Input.Map q41 q82 q85) : Obj) :) (((Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (FQ.Input.Map q41 q85 q85) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q59 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q59 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q59 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) q82.val) q85.val) q85.val) q86) : (Transfer.Prog.Env
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2))) :) ((Chime.fst : (AW (Du (Du (hall z m))) (Du (hall z m)))) :) (((fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))⟩, Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))⟩, LinearMap.prod (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))
        (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))).Sig)⟩) : (ShelfModel.Sample → (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2)) :) (((fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig) : ((i : ShelfModel.Sample) → (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig × (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig →ₗ[Grid.𝕜
        (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g] (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))).Sig)) :) q123 q124 :); have q126 := (@Transfer.Prog.models_push q45.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q97
        (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) => Shape ρ.1.2.g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) =>
        Shape ρ.2.g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) => Shape ρ.1.2.g) => @Shape.Hom ρ.1.1.2.g ρ.1.2 ρ.2) q97 (Transfer.Prog.push
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) => Shape ρ.1.2.g) q59 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => FQ.Frame) => Shape ρ.2.g) q59
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q41.f) (@Subtype.val (NSA.Obj.El q59) (fun (a : NSA.Obj.El q59) => FQ.Input.Active q41 a) q82)) q89) (@Chime.snd z.G
        (FQ.Input.sig q41) (@QBar.C z.G (FQ.Input.P q41) (FQ.Input.marks q41) (Scale.res z.G (FQ.Input.D q41)) (FQ.Input.sig q41) (@QGauge.toQBar z.G (FQ.Input.P q41) (FQ.Input.marks q41) q52 (Scale.res z.G (FQ.Input.D q41))
        (FQ.Input.sig q41) (@FQ.Mill.toQGauge q41 m))) (@Du z.G (FQ.Input.sig q41) (@QBar.C z.G (FQ.Input.P q41) (FQ.Input.marks q41) (Scale.res z.G (FQ.Input.D q41)) (FQ.Input.sig q41) (@QGauge.toQBar z.G (FQ.Input.P q41)
        (FQ.Input.marks q41) q52 (Scale.res z.G (FQ.Input.D q41)) (FQ.Input.sig q41) (@FQ.Mill.toQGauge q41 m))) (@hall z qi1 m)))) q87 (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))⟩, Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))⟩, Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))⟩, LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig⟩) (fun i =>
        LinearMap.prod (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run
        (q36.run (q45.run i))))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))).Sig) (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))))).Sig) q98 (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q125) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (FQ.Input.Map q41 q48 (@Knobs.prod
        (FQ.Input.knobs q41) q49 q49)) _ q54 _ (fun (i : ShelfModel.Sample) => @HAdd.hAdd (@Shape.Hom ((Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (@Shape.Hom ((Production.frame (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))))) (@Shape.Hom ((Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) _ (LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig) (LinearMap.prod (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery)
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig)) q81 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q126) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q45.stage) (@Transfer.tr_std q45.stage Type Oracle.World) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q128 (@Transfer.tr_std q45.stage Type ℝ) :); have q130 := (@Transfer.Prog.models_push q45.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q55 (fun i =>
        ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample) => @FQ.Frame.feeMap (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))))
        (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Bundle.prod (Script.note (Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toProgram) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i)))))) (Script.note (Program.script (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))).toProgram) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i))))))) (@HAdd.hAdd (@Shape.Hom ((Production.frame
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))
        (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (@Shape.Hom ((Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))))
        (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (@Shape.Hom ((Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) _
        (LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))))).Sig (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo
        (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig) (LinearMap.prod (Stage.slotMul (Scenery.stage (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.fst (Grid.𝕜
        (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig)
        (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run
        (q45.run i))))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))).Sig) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig))) q129
        (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q127) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q38 (q45.run i)) q130 (Rep.reidx q39 q45) :);
        have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds (fixed ℝ) q55 w) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval q55 w) _ (fun (i : ShelfModel.Sample) =>
        @FQ.Frame.feeMap (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Bundle.prod (Script.note (Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toProgram) (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i)))))) (Script.note (Program.script (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toProgram)
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (Script.Mark.mask (some (q27 (q36.run (q45.run i))))))) (@HAdd.hAdd (@Shape.Hom ((Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))))
        (@Shape.Hom ((Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) (@Shape.Hom ((Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Shape.prod (Scenery.Stereo (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery
        (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))))) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))))) _ (LinearMap.snd (Grid.𝕜 (Production.frame (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig) (LinearMap.prod (Stage.slotMul (Scenery.stage (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run
        (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig
        (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))).Sig) (Stage.slotMul (Scenery.stage (q2 (q5.run
        (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery) (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))) (q16 (q24.run (q26.run (q36.run (q45.run i))))) ∘ₗ LinearMap.snd (Grid.𝕜
        (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run
        (q26.run (q36.run (q45.run i))))))))).Sig (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))))).Sig) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))).g) (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run
        (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2
        (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig (Shape.prod (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))))) (Scenery.Stereo (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).toScenery (Production.shard (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i)))))))))).Sig)) (q38 (q45.run i)))
        (@Transfer.Prog.models_empty q45.stage) q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ (fun i => q29 (q36.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx
        (Rep.reidx q30 q36) q45) :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (s._proof_1 z) _ q71 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (s z) _ (fun i => (q2 (q5.run (q15.run (q24.run (q26.run
        (q36.run (q45.run i))))))).dial.s) q134 q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd b (s z)) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (b + s z) _
        (fun i => q29 (q36.run (q45.run i)) + (q2 (q5.run (q15.run (q24.run (q26.run (q36.run (q45.run i))))))).dial.s) q133 q137 :); have q139 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q138 :); have q142 := (fun
        (q140 : ShelfModel.Sample) => q0 _ (q25 (q26.run (q36.run (q45.run q140)))) (q37 (q45.run q140)) (q46 q140) :); (Transfer.doneBase q45.stage _ (Transfer.finish _ _ q139 q142) :) :);
        (Transfer.dischargeProof _ _ _ hw _ q44 q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type Oracle.World) q145 :) :); (Transfer.dischargeProof _ _ _ hb _ q35 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q26.stage Type ℝ) q148 :) :); (Transfer.discharge _ _ (U z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q15) q24))) q150 :) :); (Transfer.dischargeProof _ _ _ ha _ q23 q152 :) :); (Transfer.discharge _ _ (Scalar z) _ _ q14 q153 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q156 :)
      exact Transfer.doneClose _ _ q158); clear u b a hb ha w hw; intro P a ha u b hb w hw)
  exact le_of_eq_of_le (P.on_plain w u a) ((P.voice hw).keepsSlot a ha u b hb)

/-- Scalar invariance by two-slot sum rank. -/
theorem button_keeps (a) {u} (sharp : z.Sharp u) :
    let X := z.line m (z.mask u)
    ((z.button m a).prod (z.button m a)).image X ≤ X := by
  dsimp only
  by_cases ha : z.Admits a
  swap
  · rw [Hom.image_le_iff,z.button_invalid m ha]
    intro x _
    have h :
        (0 : z.hall m ⟶ₕ z.hall m).prod (0 : z.hall m ⟶ₕ z.hall m) = 0 := by ext; simp
    simp [h]
  have := z.instWholeHall m
  obtain ⟨b,hb,le⟩ := sharp
  rw [z.button_eq m ha]
  apply Chime.keeps_plain
  have h := z.fine_note (z.mask u)
  rw [zone_line, ← m.prod_ingot h h]
  apply m.dim_image_le (z.input.fine_prodOre h h)
  intro w hw
  have := z.plain_fee m hb ha hw
  dsimp only at this
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := FQ.Input.instLightGMarks (input z)
   let q3 := mask z u
   let q4 := ieval (FQ.Input.feeMap (input z) (FQ.Input.prodOre (input z) (note z q3) (note z q3)) (Chime.twice (hall z m) (slot z a))) w
   let q5 := line z m q3
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := q4 - Scale.R.val (Sub.dim q5)
   let q10 := max q9 0
   let q11 := Tropic.Op.sub q8 q10 (Tropic.Step.zero q8)
   let q12 : (Tropic.Basis q8) := { base := 33, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (b - rate z q3) 0) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q10) fun h => q11))
                                      (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q9) fun h => Scale.R.val (Sub.dim q5)) (Tropic.fork q8 6 (fun h => q4) fun h => Tropic.Op.sub q8 q10 q9))) (Tropic.fork q8 11 (Tropic.fork q8 9
     (Tropic.fork q8 8 (fun h => Tropic.Step.zero q8) fun h => b) (Tropic.fork q8 10 (fun h => s z) fun h => b + s z)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 q4 (b + s z)) fun h => rate z q3 - Scale.R.val
     (Sub.dim q5)) (Tropic.fork q8 14 (fun h => rate z q3) (Tropic.fork q8 15 (fun h => b - rate z q3) fun h => Tropic.Op.sub q8 (max (b - rate z q3) 0) (b - rate z q3))))) }
   have q13 := Tropic.spot_intro q8 q12 5 (Scale.R.val (Sub.dim q5)) 33 rfl rfl
   have q14 := Tropic.Op.subRow q8 q4 (Scale.R.val (Sub.dim q5))
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 4 q9 33 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q8 q12 6 q4 33 rfl rfl) q14
   have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q12 7 _ 33 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q10 33 rfl rfl) (Tropic.Op.subRow q8 q10 q9)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 9 b 33 rfl rfl) _ _ (Tropic.spot_intro q8 q12 10 (s z) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q12 11 (b + s z) 33 rfl rfl) rfl
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 3 q11 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 8 _ 33 rfl rfl) q10 _ (Tropic.spot_intro q8 q12 2 q10 33 rfl rfl)
     (@Tropic.Op.subRow q8 q10 _))) _ q18
   have q20 := Tropic.spot_intro q8 q12 15 (b - rate z q3) 33 rfl rfl
   have q21 := Tropic.spot_intro q8 q12 14 (rate z q3) 33 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ (Tropic.spot_intro q8 q12 9 b 33 rfl rfl) (Tropic.Op.subRow q8 b (rate z q3))
   have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 16 _ 33 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q8 q12 0 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 12 _ 33 rfl rfl) _ _ (Tropic.spot_intro q8 q12 11 (b + s z) 33 rfl rfl) q4 _
     (Tropic.spot_intro q8 q12 6 q4 33 rfl rfl) (@Tropic.Op.subRow q8 q4 _)) _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 13 _ 33 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q8 q12 14 _ 33 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19) _ q24
   have q26 := Tropic.spot_intro q8 q12 8 (Tropic.Step.zero q8) 33 rfl rfl
   have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q8))
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q25) (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q26 q27)
   let q31 := Tropic.Step.two q8
   have q32 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 3 q11 33 rfl rfl) _ _ q26 q10 _ (Tropic.spot_intro q8 q12 2 q10 33 rfl rfl)
     (@Tropic.Op.subRow q8 q10 _)))
   have q33 := Tropic.Lin.ofGood _ _ false q10 false _ _ q26 rfl
   have q38 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (input z).G) (Tropic.Step.one q8) (s z)) (@Iff.refl _) (@And.right _ _ (@s_size z))
   have q48 := Tropic.spot_intro q8 q12 1 (Tropic.Step.one q8) 33 rfl rfl
   have q61 := Tropic.spot_intro q8 q12 12 (Tropic.Op.sub q8 q4 (b + s z)) 33 rfl rfl
   have q62 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q4 (b + s z))) (Tropic.Op.leSub q8 q4 (b + s z)) this
   have q65 := Tropic.Op.maxX q8 (b - rate z q3) (Tropic.Step.zero q8)
   have q66 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q8 q12 16 _ 33 rfl rfl) q65
   have q77 := Tropic.spot_intro q8 q12 0 (max (b - rate z q3) 0) 33 rfl rfl
   have q78 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (input z).G) (Tropic.Step.one q8) (max (b - rate z q3) 0)) (@Iff.refl _) le
   have q79 := Tropic.checked q8 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
   have q81 := fun (q1 : ¬AlmostLE (Scale.v (input z).G) q4 (Scale.R.val (Sub.dim q5))) => have q37 := (fun (q36 : ¬Tropic.Cmp q8 (Scale.v (input z).G) (Tropic.Step.one q8) q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :);
     have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q41 := (fun (q30 : ¬Tropic.Cmp q8 q31 q10 q11) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q12 3 q11 33 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q33 (Tropic.Pack.spot (Nat.pow 33 3)) q34 :); (Tropic.Lin.finish q8 q12 false q10 false (Tropic.Pack.spot
     (Nat.pow 33 2)) (Tropic.spot_intro q8 q12 2 q10 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0 (@Tropic.checked q8 q12 _ 33 rfl rfl) q39 :) :); have q44 := (fun
     (q29 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) => have q42 := (Tropic.Op.maxComp q8 q9 (Tropic.Step.zero q8) q29 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 q42 :) :);
     have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :); have q46 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q12 7 _ 33 rfl rfl) q45 :); have q49 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q39 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q8 q12 2 q10 33 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q8 (Scale.v
     (input z).G)) :); have q53 := (fun (q47 : Tropic.Cmp q8 q31 q11 (s z)) => have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q8 q12 _ _ (@Tropic.Mag.weak q8 q12 _ q31 q10 _ (Tropic.spot_intro q8 q12 2 q10 33 rfl rfl) q11 _
     (Tropic.spot_intro q8 q12 3 q11 33 rfl rfl) (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q12 _ q31 q11 _ (Tropic.spot_intro q8 q12 3 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q12 10
     (s z) 33 rfl rfl) q47 q49 (@Tropic.Mag.twoMark q8 _))) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q12 10 (s z) 33 rfl rfl) _ _ q48 q38 (Tropic.Step.cmp_link _ _ _ _ q47 q49) _ q51
     (@Tropic.checked q8 q12 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q12 10 (s z) 33 rfl rfl) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q54 :); have q59 := (fun (q56 : Tropic.Promo q8 true q11 (rate z q3 - Scale.R.val (Sub.dim q5))) =>
     have q57 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q8 q12 _ _ (@Tropic.Mag.weak q8 q12 _ q31 q10 _ (Tropic.spot_intro q8 q12 2 q10 33 rfl rfl) q11 _ (Tropic.spot_intro q8 q12 3 q11 33 rfl rfl)
     (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q12 _ q31 q11 _ (Tropic.spot_intro q8 q12 3 q11 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 13 _ 33 rfl rfl)
     (@Tropic.Step.promo_cmp q8 q11 _ _ q56) q49 (@Tropic.Mag.twoMark q8 _))) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q12 13 _ 33 rfl rfl) _ _ q48 (@Iff.mp _ _ (@Iff.refl _) (@dim_line z qi1 m q3))
     (@Tropic.Step.cmp_link q8 q31 q11 _ (@Tropic.Step.promo_cmp q8 q11 _ _ q56) q49) _ q57 (@Tropic.checked q8 q12 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q8 q12 13 _ 33 rfl rfl) q59 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q61 q62) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 13))) q60 :); have q72 := (fun (q69 : Tropic.Good q8 true true q11) => have q70 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q8 q9 (Tropic.Step.zero q8)) q69 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q39 q70 :) :); have q74 := (fun (q6 : ¬Tropic.Promo q8 true q11 (max (b - rate z q3) 0)) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q12 0 _ 33 rfl rfl) q6 :);
     have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q64 (Tropic.Pack.spot (Nat.pow 33 16)) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q28 _ q55) _
     (Tropic.Lin.plus _ _ _ _ _ q63 _ q67) :); (Tropic.Lin.finish q8 q12 true q11 true (Tropic.Pack.spot (Nat.pow 33 3)) (@Tropic.spot_intro q8 _ 3 q11 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))))))) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.spot
     (Nat.pow 33 16))))) q68 0 (@Tropic.checked q8 q12 _ 33 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :); have q76 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q8 q12 _ _
     (@Tropic.Mag.weak q8 q12 _ q31 q10 _ (Tropic.spot_intro q8 q12 2 q10 33 rfl rfl) q11 _ (Tropic.spot_intro q8 q12 3 q11 33 rfl rfl) (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q12 _ q31 q11 _
     (Tropic.spot_intro q8 q12 3 q11 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 0 _ 33 rfl rfl) q75 q49 (@Tropic.Mag.twoMark q8 _))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q77 _ _ q48 q78
     (Tropic.Step.cmp_link _ q31 _ _ q75 q49) _ q76 q79 :); (Tropic.Mag.finish _ _ q80 :)
   exact Classical.byContradiction q81)

end OAI.NumberTheory.EllipticRank.Casting.Performance
