-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Arrow.Alto
public import OAI.NumberTheory.EllipticRank.Arrow.Hall
public import OAI.NumberTheory.EllipticRank.Arrow.Audition
public import OAI.NumberTheory.EllipticRank.Arrow.Broadcast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire note

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

/-- Posted rate gives total dimension; Voice graph gives full rank
on first projection at good worlds, through negligible `s`.
So we have a graph! -/
theorem gate_isGraph {a} (ha : z.Valid a) :
    (z.line m (z.gate a)).IsGraph ⊤ := by
  apply Chime.isGraph
  · rw [← Sub.dim_zone, dim_hall]
    have := z.dim_line m (z.gate a)
    rw [rate_gate] at this
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := (input z).G
     have q3 := FQ.Input.instLightGMarks (input z)
     let q4 := Sub.dim (line z m (gate z a))
     let q5 := volume z
     let q6 := Scale.res z.G q5
     have q7 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
     have q8 := Tropic.Op.impApp _ _ (@Scale.res_approx q2 q5) q7
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := Scale.v q2
     let q12 := Tropic.Step.one q10
     let q13 := q5 - Scale.R.val (Scale.res q2 q5)
     have q14 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q13) (@Iff.refl _) q8
     let q16 := Scale.R.val q4
     let q17 := Scale.R.val q6
     let q18 := Tropic.Op.sub q10 q16 q17
     have q19 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h => q18)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q17) fun h => q16)
       (Tropic.fork q10 5 (fun h => q5 - q16) fun h => q5)) }) 5 (q5 - q16) 13 rfl rfl
     have q20 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h => q18)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q17) fun h => q16)
       (Tropic.fork q10 5 (fun h => q5 - q16) fun h => q5)) }) 4 q16 13 rfl rfl
     have q21 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h => q18)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q17) fun h => q16)
       (Tropic.fork q10 5 (fun h => q5 - q16) fun h => q5)) }) 6 q5 13 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 (Tropic.Op.subRow q10 q5 q16)
     have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q10 _ 0 q13 13 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 q17 13 rfl rfl) _ _ q21 (Tropic.Op.subRow q10 q5 q17)
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ q18 _ (@Tropic.spot_intro q10 _ 2 q18 13 rfl rfl) q17 _ (@Tropic.spot_intro q10 _ 3 q17 13 rfl rfl) q16 _
       (@Tropic.spot_intro q10 _ 4 q16 13 rfl rfl) (@Tropic.Op.subRow q10 q16 q17))) _ q24
     let q30 := Tropic.Step.two q10
     have q40 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h => q18)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q17) fun h => q16)
       (Tropic.fork q10 5 (fun h => q5 - q16) fun h => q5)) }) 1 q12 13 rfl rfl
     have q41 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h => q18)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q17) fun h => q16)
       (Tropic.fork q10 5 (fun h => q5 - q16) fun h => q5)) }) 2 q18 13 rfl rfl
     have q54 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h => q18)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q17) fun h => q16)
       (Tropic.fork q10 5 (fun h => q5 - q16) fun h => q5)) }) 0 q13 13 rfl rfl
     have q56 := Tropic.checked q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h => q18)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q17) fun h => q16)
       (Tropic.fork q10 5 (fun h => q5 - q16) fun h => q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
     have q58 := fun (q1 : ¬q4 ≤ q6) => have q29 := (fun (q27 : Tropic.Good q10 false false q18) => have q28 := (@Iff.mpr _ (Tropic.Good q10 true true q18) (Tropic.Op.leSub q10 q16 q17) (Tropic.Step.of_zero _ _ true q27) :); (q1 (Iff.mpr
       (@RTrop.le q2 q4 q6) q28) :) :); have q36 := (fun (q33 : q16 = q17) => have q34 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q16 q17) q33) :); have q35 := (@Iff.mpr _ (Tropic.Good q10 true true q18)
       (Tropic.Op.leSub q10 q16 q17) q34 :); (q1 (Iff.mpr (@RTrop.le q2 q4 q6) q35) :) :); have q37 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2 q4 q6) (Iff.mpr (@Iff.refl _) q36) :); have q39 := (fun (q32 : ¬Tropic.Cmp q10 q11 q12 q18) =>
       @Iff.mp _ (¬¬Grow q11 1 (q16 - q17)) (@Iff.refl _) q37 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q41 (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q14)
       (Tropic.Mag.rootMark q10 q11) :); have q45 := (fun (q26 : Tropic.Promo q10 false q18 (q5 - q16)) => have q31 := (Tropic.Step.cmp_link _ q30 _ _ (@Tropic.Step.promo_cmp q10 q18 _ _ q26) q29 :);
       have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.weak q10 _ q11 q30 q18 _ q41 _ _ q19 (@Tropic.Step.promo_cmp q10 q18 _ _ q26) q29 (@Tropic.Mag.twoMark q10 q11)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _
       (@Tropic.spot_intro q10 _ 1 q12 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) q31 _ q43 (@Tropic.checked q10 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q50 := (fun (q48 : Tropic.Good q10 true true q18) => q1
       (@Iff.mpr _ _ (@RTrop.le q2 q4 q6) (@Iff.mpr _ _ (Tropic.Op.leSub q10 q16 q17) q48)) :); have q52 := (fun (q15 : ¬Tropic.Promo q10 true q18 q13) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (@Tropic.Lin.ofNotPromo q10 _ q18 _ q13 _ (@Tropic.spot_intro q10 _ 0 q13 13 rfl rfl) q15) :); have q47 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q18 _ q25) _ q46 :); (Tropic.Lin.finish q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12) fun h => q18)) (Tropic.fork q10 4 (Tropic.fork q10 3
       (fun h => q17) fun h => q16) (Tropic.fork q10 5 (fun h => q5 - q16) fun h => q5)) }) true q18 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q10 _ 2 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q47 0 (@Tropic.checked q10 _ _ 13 rfl rfl) q50 :) :);
       have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q55 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.weak q10 _ q11 q30 q18 _ q41 q13 _ q54 q53 q29 (@Tropic.Mag.twoMark q10 q11)) :);
       have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q40 q14 (Tropic.Step.cmp_link _ q30 _ _ q53 q29) _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
     exact Classical.byContradiction q58)
  · rw [dim_hall, zone_line]
    apply m.le_dim_image (z.fine_note _)
    intro w hw
    have : z.volume ≤ z.input.feeMap (z.note (z.gate a)) (Chime.fst (V:=z.hall m)) w + z.s := by
      change z.volume ≤ z.input.feeMap (z.note (z.gate a)) (@Knobs.fst z.input.knobs z.padWire z.padWire) w + z.s
      (suffices q0 : ∀ (P : Production) (w : Oracle.World), FQ.Frame.Good (Production.frame P) w → ∀ {a : Housing.Stock.Table P.stock}, Housing.Gate P.stock a → Shape.vol (Scenery.Stereo P.toScenery (Production.shard P)) ≤ FQ.Frame.feeMap
         (Production.frame P) (Script.note (Program.script P.toProgram) (Production.shard P) (Script.Mark.gate a)) (LinearMap.fst (Grid.𝕜 (Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)).Sig
         (Scenery.Stereo P.toScenery (Production.shard P)).Sig) w + P.dial.s from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1
          let q10 := input z
          let q20 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
          let q21 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q20
          let q37 := padWire z
          let q38 := note z (gate z a)
          let q39 := @Knobs.fst (FQ.Input.knobs q10) q37 q37
          let q40 := FQ.Input.feeMap q10 q38 q39
          let q41 := ieval q40 w
          have q42 := @FQ.Input.feeMap._proof_1 q10 (pairWire z) q37 q38 q39
          let q44 := FQ.Input.shapes q10
          let q45 := q37.val
          have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q79 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
            have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
            (frameOf._proof_1 z.p) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q10.f _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q9 :); have q77 := (fun
            (q6 : ShelfModel.Sample → Oracle.World) (q7 : Rep q4.stage w q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q6 q11 q7 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            FQ.Frame.Good ρ.1.2 ρ.2) _ _ q12 :); have q76 := (fun (q14 : Reidx q4.stage) (q15 : ∀ (i : ShelfModel.Sample), FQ.Frame.Good (Production.frame (q2 (q4.run (q14.run i)))) (q6 (q14.run i))) =>
            have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q4) q14) :);
            have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run (q14.run i))).dial.toEnv)
            (@Transfer.Prog.models_empty q14.stage) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q16 :); have q22 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
            Housing.Stock ρ.2.d) q21 q20 (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q14.run i))).dial.toEnv⟩) (fun i => (q2 (q4.run (q14.run i))).stock) q18 q19 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Housing.Stock.Table ρ.2) _ _ q22 :); have q75 := (fun (q24 : Reidx q14.stage) (q25 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q4.run (q14.run (q24.run i)))).stock) (q26 : Rep q24.stage a q25) =>
            have q27 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run (q14.run (q24.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q24.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q14) q24))) :);
            have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q24) :);
            have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q28 :); have q30 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q21 q20 (stock z) (fun i =>
            ⟨PUnit.unit, (q2 (q4.run (q14.run (q24.run i)))).dial.toEnv⟩) (fun i => (q2 (q4.run (q14.run (q24.run i)))).stock) q27 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.readType
            ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q21 q20 (stock z))) _ a _ q25 q30 q26 :);
            have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q31 :); have q74 := (fun (q33 : Reidx q24.stage) (q34 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q4.run (q14.run (q24.run (q33.run i))))).stock
            (q25 (q33.run i))) => have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (volume._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx
            (Rep.reidx (Rep.reidx q3 q4) q14) q24) q33)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (volume z) _ (fun i => Shape.vol (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery
            (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i)))))))) (@Transfer.Prog.models_empty q33.stage) q35 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q10.f _ (fun i =>
            Production.frame (q2 (q4.run (q14.run (q24.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q24) q33))) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q24) q33)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q44 _ q45 _
            (fun i => Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))) q43 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.1.2.g) q44 _ q45 _ (fun i => Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))) q47 q46 :);
            have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q10 q45 q45) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q44 _ ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo
            (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))) (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run
            (q14.run (q24.run (q33.run i)))))))) q43 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q44 _ q37.val _ (fun i => Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery
            (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))) q50 q46 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (gate._proof_1 z a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q24) q33)) (@Rep.reidx _ _ _ a q25 q26 q33)) :); have q53 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q4) q14) q24) q33 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run (q24.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q53 :);
            have q55 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
            (fixed Production) Transfer.Prog.empty z.p) (gate z a) (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run (q24.run (q33.run i))))⟩) (fun i => Script.Mark.gate (q25 (q33.run i))) q54 q52 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
            (@note._proof_1 _ qi1 (gate z a)) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (FQ.Input.Ore q10 (pairWire z)) _ q38 _ (fun i => Script.note (Program.script (q2 (q4.run (q14.run (q24.run
            (q33.run i))))).toProgram) (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i)))))) (Script.Mark.gate (q25 (q33.run i)))) q51 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_6 q10 q37 q37) _
            (@Transfer.Prog.models_push _ _ _ q44 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q44 _ _ _ _ q43 q46) q46) :); have q59 := (@Transfer.Prog.models_push q33.stage
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (FQ.Input.Map q10 (pairWire z) q37) (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (FQ.Input.Ore q10 (pairWire z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ =>
            Shape ρ.1.2.g) q44 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q44 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q10.f) (pairWire z).val) q45) q38) q39
            (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q14.run (q24.run (q33.run i)))))⟩, Shape.prod (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run
            (q33.run i))))))) (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i)))))))⟩, Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery
            (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))⟩, Script.note (Program.script (q2 (q4.run (q14.run (q24.run (q33.run i))))).toProgram) (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))
            (Script.Mark.gate (q25 (q33.run i)))⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q14.run (q24.run (q33.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard
            (q2 (q4.run (q14.run (q24.run (q33.run i))))))).Sig (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))).Sig) q57 q58 :);
            have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type Oracle.World) :);
            have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q60 (@Transfer.tr_std q33.stage Type ℝ) :); have q62 := (@Transfer.Prog.models_push q33.stage
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q40 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => FQ.Frame.feeMap (Production.frame (q2 (q4.run (q14.run (q24.run (q33.run i)))))) (Script.note
            (Program.script (q2 (q4.run (q14.run (q24.run (q33.run i))))).toProgram) (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i)))))) (Script.Mark.gate (q25 (q33.run i)))) (LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run
            (q14.run (q24.run (q33.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))).Sig (Scenery.Stereo (q2 (q4.run (q14.run (q24.run
            (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))).Sig)) q61 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q6 (q14.run (q24.run (q33.run i)))) q62 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q24) q33) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds
            (fixed ℝ) q40 w) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q41 _ (fun i => FQ.Frame.feeMap (Production.frame (q2 (q4.run (q14.run (q24.run (q33.run i)))))) (Script.note (Program.script (q2
            (q4.run (q14.run (q24.run (q33.run i))))).toProgram) (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i)))))) (Script.Mark.gate (q25 (q33.run i)))) (LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q14.run (q24.run
            (q33.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))).Sig (Scenery.Stereo (q2 (q4.run (q14.run (q24.run
            (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))).Sig) (q6 (q14.run (q24.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
            (s._proof_1 z) _ q54 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (s z) _ (fun i => (q2 (q4.run (q14.run (q24.run (q33.run i))))).dial.s) q65 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℝ Real.instAdd q41 (s z)) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q41 + s z) _ (fun i => FQ.Frame.feeMap (Production.frame (q2 (q4.run (q14.run (q24.run (q33.run i))))))
            (Script.note (Program.script (q2 (q4.run (q14.run (q24.run (q33.run i))))).toProgram) (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i)))))) (Script.Mark.gate (q25 (q33.run i)))) (LinearMap.fst (Grid.𝕜
            (Production.frame (q2 (q4.run (q14.run (q24.run (q33.run i)))))).g) (Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))).Sig (Scenery.Stereo
            (q2 (q4.run (q14.run (q24.run (q33.run i))))).toScenery (Production.shard (q2 (q4.run (q14.run (q24.run (q33.run i))))))).Sig) (q6 (q14.run (q24.run (q33.run i)))) + (q2 (q4.run (q14.run (q24.run
            (q33.run i))))).dial.s) q36 q68 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q69 :); have q72 := (fun (q71 : ShelfModel.Sample) => q0 _ _ (q15 (q24.run (q33.run q71))) (q34 q71) :);
            (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q70 q72) :) :); (Transfer.dischargeProof _ _ _ ha _ q32 q74 :) :); (Transfer.discharge _ _ (Table z) _ _ q23 q75 :) :); (Transfer.dischargeProof _ _ _ hw _ q13 q76 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Oracle.World) q77 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q79 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q81 :)
          exact Transfer.doneClose _ _ q83); clear a ha w hw; intro P w hw a ha)
      exact ((P.voice hw).graph a ha).2
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Scale.v (input z).G
     let q3 := volume z
     have q4 := FQ.Input.instLightGMarks (input z)
     let q5 := @ieval Oracle.Worlds (fixed Real) (@FQ.Input.feeMap (input z) (@pairWire z qi1) (@wire (input z).G (FQ.Input.sig (input z)) (@QBar.C (input z).G (FQ.Input.P (input z)) (FQ.Input.marks (input z)) (Scale.res (input z).G
       (FQ.Input.D (input z))) (FQ.Input.sig (input z)) (@QGauge.toQBar (input z).G (FQ.Input.P (input z)) (FQ.Input.marks (input z)) q4 (Scale.res (input z).G (FQ.Input.D (input z))) (FQ.Input.sig (input z)) (@FQ.Mill.toQGauge
       (input z) m))) (@hall z qi1 m)) (@note z qi1 (gate z a)) (@Chime.fst (input z).G (FQ.Input.sig (input z)) (@QBar.C (input z).G (FQ.Input.P (input z)) (FQ.Input.marks (input z)) (Scale.res (input z).G (FQ.Input.D (input z)))
       (FQ.Input.sig (input z)) (@QGauge.toQBar (input z).G (FQ.Input.P (input z)) (FQ.Input.marks (input z)) q4 (Scale.res (input z).G (FQ.Input.D (input z))) (FQ.Input.sig (input z)) (@FQ.Mill.toQGauge (input z) m))) (@hall z qi1 m))) w
     let q6 := Scale.R.val (Scale.res z.G q3) - q5
     let q7 := max q6 0
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Op.sub q9 q7 (Tropic.Step.zero q9)
     let q11 := Tropic.Step.one q9
     let q12 := q3 - Scale.R.val (Scale.res (input z).G q3)
     let q13 : (Tropic.Basis q9) := { base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => Tropic.Step.zero q9) fun h => q7)) (Tropic.fork q9 3 (fun h => s z) (Tropic.fork q9 4
                                        (fun h => q11) fun h => q6))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q5) (Tropic.fork q9 7 (fun h => Scale.R.val (Scale.res z.G q3)) fun h => Tropic.Op.sub q9 q7 q6)) (Tropic.fork q9 10
       (Tropic.fork q9 9 (fun h => q5 + s z) fun h => Tropic.Op.sub q9 q3 (q5 + s z)) (Tropic.fork q9 11 (fun h => q3) fun h => q12))) }
     have q14 := Tropic.spot_intro q9 q13 1 (Tropic.Step.zero q9) 25 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q13 0 q10 25 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q9 q13 2 q7 25 rfl rfl) (Tropic.Op.subRow q9 q7 (Tropic.Step.zero q9))
     have q16 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q15)
     let q18 := Tropic.Step.two q9
     have q19 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
     have q20 := Tropic.Op.impApp _ _ (@Scale.res_approx ((input z).G) q3) q19
     have q21 := @Iff.mp _ (¬Tropic.Cmp q9 q2 q11 q12) (@Iff.refl _) q20
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q6 _ (@Tropic.spot_intro q9 q13 5 q6 25 rfl rfl) q5 _ (@Tropic.spot_intro q9 q13 6 q5 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 7 _ 25 rfl rfl)
       (@Tropic.Op.subRow q9 _ q5))) _ (@Tropic.Lin.rzPlus q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 8 _ 25 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 5 q6 25 rfl rfl) q7 _ (Tropic.spot_intro q9 q13 2 q7 25 rfl rfl)
       (@Tropic.Op.subRow q9 q7 q6)) _ (Tropic.Lin.rzNeg _ _ _ q15))
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 10 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 9 _ 25 rfl rfl) q3 _ (@Tropic.spot_intro q9 q13 11 q3 25 rfl rfl)
       (@Tropic.Op.subRow q9 q3 _)) _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q12 _ (Tropic.spot_intro q9 q13 12 q12 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 7 _ 25 rfl rfl) q3 _ (@Tropic.spot_intro q9 q13 11 q3 25 rfl rfl)
       (@Tropic.Op.subRow q9 q3 _)))
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 q5 _ (@Tropic.spot_intro q9 q13 6 q5 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 9 _ 25 rfl rfl) rfl) _ q24
     have q26 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
     have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
     have q45 := Tropic.spot_intro q9 q13 10 (Tropic.Op.sub q9 q3 (q5 + s z)) 25 rfl rfl
     have q46 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q3 (q5 + s z))) (@Tropic.Op.leSub q9 q3 _) this
     have q63 := fun (q1 : ¬AlmostLE q2 (Scale.R.val (Scale.res z.G q3)) q5) => have q30 := (fun (q29 : ¬Tropic.Cmp q9 q2 q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q21) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q13 4 q11 25 rfl rfl) _ _ (Tropic.spot_intro q9 q13 2 q7 25 rfl rfl) (Classical.byContradiction q30)
       (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.rootMark q9 q2) :); have q59 := (fun (q17 : Tropic.Cmp q9 q18 q7 q10) => have q33 := (fun (q28 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q7 q6)) =>
       have q32 := (Tropic.Op.maxComp q9 q6 (Tropic.Step.zero q9) q28 :); (Tropic.Step.cmp_link _ _ _ _ q17 q31 q32 :) :); have q34 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q33) :);
       have q35 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q9 q13 8 _ 25 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q14 q27) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 8))) q35 :); have q42 := (fun (q37 : Tropic.Cmp q9 q18 q10 (s z)) => have q38 := (Tropic.Step.cmp_link _ _ _ _ q37 (Tropic.Step.cmp_link _ _ _ _ q17 q31) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _
       (@Tropic.Mag.plus q9 q13 q2 _ (@Tropic.Mag.weak q9 q13 q2 q18 q7 _ (Tropic.spot_intro q9 q13 2 q7 25 rfl rfl) q10 _ (Tropic.spot_intro q9 q13 0 q10 25 rfl rfl) q17 q31 (@Tropic.Mag.twoMark q9 q2)) _
       (@Tropic.Mag.weak q9 q13 q2 q18 q10 _ (Tropic.spot_intro q9 q13 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q9 q13 3 (s z) 25 rfl rfl) q37 (Tropic.Step.cmp_link _ _ _ _ q17 q31) (@Tropic.Mag.twoMark q9 q2))) :);
       have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q13 3 (s z) 25 rfl rfl) _ _ (Tropic.spot_intro q9 q13 4 q11 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@s_size z))) q38 _ q40
       (@Tropic.checked q9 q13 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q13 3 (s z) 25 rfl rfl) q42 :); have q52 := (fun
       (q50 : Tropic.Good q9 true true q10) => have q51 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q9 q6 (Tropic.Step.zero q9)) q50 :); (Tropic.Step.cmp_link _ _ _ _ q17 q31 q51 :) :); have q54 := (fun
       (q22 : ¬Tropic.Promo q9 false q10 q12) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q13 12 q12 25 rfl rfl) q22 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))
       (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q45 q46) (Tropic.Pack.spot (Nat.pow 25 12)) q44 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q43 _ q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q26 _ q36) _ q48 :); (Tropic.Lin.finish q9 q13 true q10 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q9 q13 0 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
       (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.spot
       (Nat.pow 25 12))))) q49 0 (@Tropic.checked q9 q13 _ 25 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q56 := (Tropic.Step.cmp_link _ q18 _ _ q55
       (Tropic.Step.cmp_link _ _ _ _ q17 q31) :); have q57 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q9 q13 q2 _ (@Tropic.Mag.weak q9 q13 q2 q18 q7 _ (Tropic.spot_intro q9 q13 2 q7 25 rfl rfl) q10 _
       (Tropic.spot_intro q9 q13 0 q10 25 rfl rfl) q17 q31 (@Tropic.Mag.twoMark q9 q2)) _ (@Tropic.Mag.weak q9 q13 q2 q18 q10 _ (Tropic.spot_intro q9 q13 0 q10 25 rfl rfl) q12 _ (Tropic.spot_intro q9 q13 12 q12 25 rfl rfl) q55
       (Tropic.Step.cmp_link _ _ _ _ q17 q31) (@Tropic.Mag.twoMark q9 q2))) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q13 12 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q13 4 q11 25 rfl rfl) q21 q56 _ q57
       (@Tropic.checked q9 q13 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q13 0 q10 25 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 25 0)) q60 :);
       (Tropic.Lin.finish q9 q13 false q7 false (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
          (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q61) 0
          (@Tropic.checked q9 q13 _ 25 rfl rfl) q31 :)
     exact Classical.byContradiction q63)

open scoped Classical

/-- Gate action on hall, zero for invalids. -/
def play (a : z.Table) : z.hall m ⟶ₕ z.hall m :=
  if h : z.Valid a then (z.line m (z.gate a)).toHom (z.gate_isGraph m h) else 0

set_option maxRecDepth 100000 in
theorem legal_play : Legal (z.play m) := by unfold play; (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1
                                                                   let q5 := Table z
                                                                   let q7 := fun (ρ : (_ : PUnit.{1}) × Housing.Env) => Housing.Stock ρ.2.d
                                                                   let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
                                                                   let q9 := Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) q7 (Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) q7 q8) q8 (stock z)
                                                                   let q17 := input z
                                                                   have q18 := FQ.Input.instLightGMarks q17
                                                                   let q20 := hall z m
                                                                   have q24 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Production)))
                                                                   let q33 := m.C.zoneSpace
                                                                   have q34 := @gate_isGraph _ qi1 m
                                                                   have q40 := @Hom.instAllLegal q17.G (FQ.Input.sig q17) m.C q20 q20
                                                                   exact fun (q1 : Probe) => have q44 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) =>
                                                                     have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q7)))) q9 q2 :); have q11 := (@Transfer.Prog.plot_push _ _ (fun ρ => Housing.Stock.Table ρ.2)
                                                                     (fun i => Transfer.Prog.readType (Sigma q7) (fun ρ => Housing.Stock.Table ρ.2) q9) _ _ q10 q6 :); have q12 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                     Housing.Gate ρ.1.2 ρ.2) q11 :); have q32 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q2.obj)) (q15 : ∀ (j : NSA.Obj.El q13.obj), Valid z (q4 (ieval q14 j)))
                                                                     (q16 : Plot q15) => have q19 := (@Sub.legal_toHom q17.G (FQ.Input.sig q17) m.C q13 :); have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal q17.G
                                                                     (FQ.Input.sig q17) m.C) q20 q13 :); have q23 := (fun (q22 : NSA.Obj.El q13.obj) => gate._proof_1 z (q4 (ieval q14 q22)) :); have q25 := (@legal_auto _ _ _ q24
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) q13 :); have q26 := (Plot.app (@legal_ieval_const q13.obj q2.obj q14 q13)
                                                                     (plot_id q13) :); have q27 := (Transfer.Prog.plot_push _ (fun ρ => Housing.Stock.Table ρ.2.stock) q25 (Plot.app (Plot.asLegal q6 q13) q26) :);
                                                                     have q28 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_line _ qi1 m q13) (fun i => gate z (q4 (ieval q14 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q27) :); have q30 := (fun
                                                                     (q29 : NSA.Obj.El q13.obj) => @gate_isGraph _ qi1 m _ (q15 q29) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app q19 q21) q21) q28) q30
                                                                     (@plot_proof q13 _ q30) :) :); have q35 := (@plot_fun q2 (fun i => Valid z (q4 i)) (fun i x => Hom q20 q20) (trivialSpace Unit) q33 (fun i => instLawTrivialSpaceUnit
                                                                     (Valid z (q4 i))) (fun i x => Hom.instLawZoneSpace) (fun i h => Sub.toHom (line z m (gate z (q4 i))) (q34 h)) q32 :); have q41 := (fun (q36 : Probe) (q37 : NSA.Obj.El
                                                                     (Arr q36.obj q2.obj)) (q38 : ∀ (j : NSA.Obj.El q36.obj), ¬Valid z (q4 (ieval q37 j))) (q39 : Plot q38) => @legal_auto _ _ _ q40 0 q36 :); have q42 := (@plot_fun q2
                                                                     (fun i => ¬Valid z (q4 i)) (fun i x => Hom q20 q20) (trivialSpace Unit) q33 (fun i => instLawTrivialSpaceUnit ¬Valid z (q4 i)) (fun i x => Hom.instLawZoneSpace)
                                                                     (fun i h => 0) q41 :); (@plot_dite _ _ _ _ (fun i => Valid z (q4 i)) _ _ _ q12 q35 q42 :) :);
                                                                     (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Hom q20 q20) (internalSpace Dyn) q33 (fun i => instLawElInternalSpaceDyn q5) (fun i x => Hom.instLawZoneSpace)
                                                                        (fun i a => if h : Valid z a then Sub.toHom (line z m (gate z a)) (q34 h) else 0) q44 :))

theorem graph_play {a} (ha : z.Valid a) :
    (z.play m a).graph = z.line m (z.gate a) := by simp [play,ha]

theorem play_invalid {a} (ha : ¬ z.Valid a) : z.play m a = 0 := dif_neg ha

/-- Kernel-dimension bound at readiness. -/
theorem play_active {a tol} (h : z.Ready tol a) (nn : 0 ≤ tol) (mod : z.G.Mod tol) :
    (z.play m a).ker.dim ≤ z.G.res tol * (z.hall m).dim := by
  apply Chime.active
  rw [z.graph_play m (z.ready_valid h), zone_line, dim_hall]
  rw [← sub_le_iff_le_add]
  apply m.le_dim_image (z.fine_note _)
  intro w hw
  have : z.volume ≤ z.input.feeMap (z.note (z.gate a)) (Chime.snd (V:=z.hall m)) w +
      (tol * z.volume + z.s) := by
    change z.volume ≤ z.input.feeMap (z.note (z.gate a)) (@Knobs.snd z.input.knobs z.padWire z.padWire) w + _
    (suffices q0 : ∀ (P : Production) {tol : ℝ} {a : Housing.Stock.Table P.stock}, Housing.Ready P.dial.toEnv P.stock tol a → 0 ≤ tol → ∀ (w : Oracle.World), FQ.Frame.Good (Production.frame P) w → Shape.vol (Scenery.Stereo P.toScenery
       (Production.shard P)) ≤ FQ.Frame.feeMap (Production.frame P) (Script.note (Program.script P.toProgram) (Production.shard P) (Script.Mark.gate a)) (LinearMap.snd (Grid.𝕜 (Production.frame P).g) (Scenery.Stereo P.toScenery
       (Production.shard P)).Sig (Scenery.Stereo P.toScenery (Production.shard P)).Sig) w + (tol * Shape.vol (Scenery.Stereo P.toScenery (Production.shard P)) + P.dial.s) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q8 := fixed ℝ
        let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
        let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q13
        let q37 := input z
        let q45 := volume z
        let q47 := padWire z
        let q48 := note z (gate z a)
        let q49 := @Knobs.snd (FQ.Input.knobs q37) q47 q47
        let q50 := FQ.Input.feeMap q37 q48 q49
        let q51 := ieval q50 w
        let q52 := tol * q45 + s z
        have q53 := @FQ.Input.feeMap._proof_1 q37 (pairWire z) q47 q48 q49
        let q57 := FQ.Input.shapes q37
        let q58 := q47.val
        have q78 := @instAddHy._proof_1 ℝ Real.instAdd (tol * q45) (s z)
        have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q102 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
          (env._proof_1 z) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run i)).dial.toEnv) (@Transfer.Prog.models_empty q4.stage) q10 :);
          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q9 :); have q15 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 (stock z) (fun i => ⟨PUnit.unit, (q2
          (q4.run i)).dial.toEnv⟩) (fun i => (q2 (q4.run i)).stock) q11 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q15 :); have q100 := (fun (q6 : ShelfModel.Sample → ℝ)
          (q7 : Rep q4.stage tol q6) => have q99 := (fun (q17 : Reidx q4.stage) (q18 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q4.run (q17.run i))).stock) (q19 : Rep q17.stage a q18) => have q20 := (Transfer.Prog.models_push _
          (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run (q17.run i))).dial.toEnv) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q17))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run
          (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q4) q17) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q21 :); have q23 := (@Transfer.Prog.models_push q17.stage
          ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q17.run i))).dial.toEnv⟩) (fun i => (q2 (q4.run (q17.run i))).stock) q20 q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ tol _ (fun i => q6 (q17.run i)) q23 (Rep.reidx q7 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.2) (Transfer.Prog.readType
          ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 (stock z))) _ a _ q18 q24 q19 :);
          have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q25 :); have q98 := (fun (q27 : Reidx q17.stage) (q28 : ∀ (i : ShelfModel.Sample), Housing.Ready (q2 (q4.run (q17.run
          (q27.run i)))).dial.toEnv (q2 (q4.run (q17.run (q27.run i)))).stock (q6 (q17.run (q27.run i))) (q18 (q27.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage ℝ 0) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ tol _ (fun i => q6 (q17.run (q27.run i))) q29 (Rep.reidx (Rep.reidx q7 q17) q27) :);
          have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q97 := (fun (q32 : Reidx q27.stage) (q33 : ∀ (i : ShelfModel.Sample), 0 ≤ q6 (q17.run (q27.run (q32.run i)))) =>
          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx
          (Rep.reidx q3 q4) q17) q27) q32)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q37.f _ (fun i => Production.frame (q2 (q4.run (q17.run (q27.run (q32.run i))))))
          (@Transfer.Prog.models_empty q32.stage) q36 :); have q95 := (fun (q34 : ShelfModel.Sample → Oracle.World) (q35 : Rep q32.stage w q34) => have q39 := (Transfer.Prog.models_push _ (fun ρ =>
          Oracle.World) Oracle.Worlds _ w _ q34 q38 q35 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Frame.Good ρ.1.2 ρ.2) _ _ q39 :); have q94 := (fun (q41 : Reidx q32.stage) (q42 : ∀ (i : ShelfModel.Sample), FQ.Frame.Good
          (Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (q34 (q41.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q17.run (q27.run
          (q32.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q17) q27) q32) q41) :);
          have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (volume._proof_1 z) _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q45 _ (fun i => Shape.vol (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run
          (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))))) (@Transfer.Prog.models_empty q41.stage) q44 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx
          (Rep.reidx q3 q4) q17) q27) q32) q41) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q37.f _ (fun i =>
          Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (@Transfer.Prog.models_empty q41.stage) q55 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q43 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q57 _ q58 _ (fun i => Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run
          (q41.run i)))))))) q56 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q57 _ q58 _ (fun i => Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run
          (q17.run (q27.run (q32.run (q41.run i)))))))) q60 q59 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q37 q58 q58) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q57 _
          ((pairWire z).val) _ (fun i => Shape.prod (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))) (Scenery.Stereo (q2 (q4.run
          (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))))) q56 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q57 _ q47.val _
          (fun i => Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))) q63 q59 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
          Housing.Stock.Table ρ.2.stock) (Table z) _ a _ (fun i => q18 (q27.run (q32.run (q41.run i)))) q43 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q18 q19 q27) q32) q41) :);
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (gate._proof_1 z a) _ q65 :); have q67 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Mark z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (gate z a) (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))⟩) (fun i => Script.Mark.gate (q18 (q27.run
          (q32.run (q41.run i))))) q43 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@note._proof_1 _ qi1 (gate z a)) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (FQ.Input.Ore q37
          (pairWire z)) _ q48 _ (fun i => Script.note (Program.script (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toProgram) (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (Script.Mark.gate (q18
          (q27.run (q32.run (q41.run i)))))) q64 q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_7 q37 q47 q47) _ (@Transfer.Prog.models_push _ _ _ q57 _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q57 _ _ _ _ q56 q59) q59) :); have q71 := (@Transfer.Prog.models_push q41.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ =>
          Shape.Hom ρ.1.1.2 ρ.1.2) (FQ.Input.Map q37 (pairWire z) q47) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (FQ.Input.Ore q37 (pairWire z))
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q57 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame)
          (fixed FQ.Frame) Transfer.Prog.empty q37.f) (pairWire z).val) q58) q48) q49 (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))⟩, Shape.prod (Scenery.Stereo (q2 (q4.run (q17.run
          (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))) (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2
          (q4.run (q17.run (q27.run (q32.run (q41.run i))))))))⟩, Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))⟩, Script.note
          (Program.script (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toProgram) (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (Script.Mark.gate (q18 (q27.run (q32.run (q41.run i)))))⟩) (fun i =>
          LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))).g) (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run
          (q32.run (q41.run i)))))))).Sig (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))).Sig) q69 q70 :);
          have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type Oracle.World) :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q72 (@Transfer.tr_std q41.stage Type ℝ) :); have q74 := (@Transfer.Prog.models_push q41.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q8) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q8) q50 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => FQ.Frame.feeMap (Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (Script.note
          (Program.script (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toProgram) (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (Script.Mark.gate (q18 (q27.run (q32.run (q41.run i)))))) (LinearMap.snd
          (Grid.𝕜 (Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))).g) (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run
          (q41.run i)))))))).Sig (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))).Sig)) q73
          (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q71) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q34 (q41.run i)) q74 (Rep.reidx q35 q41) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 Oracle.Worlds q8 q50 w) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q51 _ (fun i => FQ.Frame.feeMap (Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (Script.note
          (Program.script (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toProgram) (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (Script.Mark.gate (q18 (q27.run (q32.run (q41.run i)))))) (LinearMap.snd
          (Grid.𝕜 (Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))).g) (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run
          (q41.run i)))))))).Sig (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))).Sig) (q34 (q41.run i)))
          (@Transfer.Prog.models_empty q41.stage) q76 :); have q79 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q27) q32) q41 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ tol _ (fun i => q6 (q17.run (q27.run
          (q32.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q45 _ (fun i => Shape.vol (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run
          (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))))) q80 q44 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul tol q45) _ q81 :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (tol * q45) _ (fun i => q6 (q17.run (q27.run (q32.run (q41.run i)))) * Shape.vol (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery
          (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))))) (@Transfer.Prog.models_empty q41.stage) q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (s._proof_1 z) _ q43 :);
          have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (s z) _ (fun i => (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).dial.s) q83 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q52 _ (fun i => q6
          (q17.run (q27.run (q32.run (q41.run i)))) * Shape.vol (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))) + (q2 (q4.run
          (q17.run (q27.run (q32.run (q41.run i)))))).dial.s) q77 (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q85) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q51 q52) _ q86 :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (q51 + q52) _ (fun i => FQ.Frame.feeMap (Production.frame (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (Script.note (Program.script (q2 (q4.run (q17.run
          (q27.run (q32.run (q41.run i)))))).toProgram) (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i))))))) (Script.Mark.gate (q18 (q27.run (q32.run (q41.run i)))))) (LinearMap.snd (Grid.𝕜 (Production.frame (q2
          (q4.run (q17.run (q27.run (q32.run (q41.run i))))))).g) (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))).Sig
          (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))).Sig) (q34 (q41.run i)) + (q6 (q17.run (q27.run (q32.run
          (q41.run i)))) * Shape.vol (Scenery.Stereo (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))).toScenery (Production.shard (q2 (q4.run (q17.run (q27.run (q32.run (q41.run i)))))))) + (q2 (q4.run (q17.run (q27.run (q32.run
          (q41.run i)))))).dial.s)) q46 q87 :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q88 :); have q92 := (fun (q90 : ShelfModel.Sample) => q0 _ (q28 (q32.run (q41.run q90))) (q33 (q41.run q90)) _ (q42 q90) :);
          (Transfer.doneBase q41.stage _ (Transfer.finish _ _ q89 q92) :) :); (Transfer.dischargeProof _ _ _ hw _ q40 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32.stage Type Oracle.World) q95 :) :);
          (Transfer.dischargeProof _ _ _ nn _ q31 q97 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q98 :) :); (Transfer.discharge _ _ (Table z) _ _ q16 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q4.stage Type ℝ) q100 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q104 :)
        exact Transfer.doneClose _ _ q106); clear a tol h nn mod w hw; intro P tol a h nn w hw)
    exact (P.voice hw).active a tol nn h
  rw [← Scale.res_mul mod (by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q2 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
                               exact Classical.byContradiction (fun (q1 : ¬Scale.Mod z.G (volume z)) => q1 q2)))]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := (input z).G
   let q3 := Scale.v q2
   let q4 := volume z
   let q5 := tol * q4
   let q6 := Scale.R.val (Scale.res z.G q4 - Scale.res z.G q5)
   have q7 := FQ.Input.instLightGMarks (input z)
   let q8 := @ieval Oracle.Worlds (fixed Real) (@FQ.Input.feeMap (input z) (@pairWire z qi1) (@wire q2 (FQ.Input.sig (input z)) (@QBar.C q2 (FQ.Input.P (input z)) (FQ.Input.marks (input z)) (Scale.res q2 (FQ.Input.D (input z)))
     (FQ.Input.sig (input z)) (@QGauge.toQBar q2 (FQ.Input.P (input z)) (FQ.Input.marks (input z)) q7 (Scale.res q2 (FQ.Input.D (input z))) (FQ.Input.sig (input z)) (@FQ.Mill.toQGauge (input z) m))) (@hall z qi1 m)) (@note z qi1 (gate z a))
     (@Chime.snd q2 (FQ.Input.sig (input z)) (@QBar.C q2 (FQ.Input.P (input z)) (FQ.Input.marks (input z)) (Scale.res q2 (FQ.Input.D (input z))) (FQ.Input.sig (input z)) (@QGauge.toQBar q2 (FQ.Input.P (input z)) (FQ.Input.marks
     (input z)) q7 (Scale.res q2 (FQ.Input.D (input z))) (FQ.Input.sig (input z)) (@FQ.Mill.toQGauge (input z) m))) (@hall z qi1 m))) w
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.one q11
   have q15 := And.right (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
   have q16 := Tropic.Op.impApp _ _ (@Scale.res_approx q2 q4) q15
   let q17 := q4 - Scale.R.val (Scale.res q2 q4)
   have q18 := @Iff.mp _ (¬Tropic.Cmp q11 q3 q12 q17) (@Iff.refl _) q16
   let q19 := q5 - Scale.R.val (Scale.res q2 q5)
   let q20 := q6 - q8
   let q21 := max q20 0
   let q22 := Tropic.Op.sub q11 q21 (Tropic.Step.zero q11)
   let q23 : (Hy ℝ) := hnatCast (pad z)
   let q24 := width z
   let q25 := q23 * q24
   let q26 : (Tropic.Basis q11) := { base := 35, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q19) (Tropic.fork q11 1 (fun h => q12) fun h => q21)) (Tropic.fork q11 3 (fun h => q22)
                                       (Tropic.fork q11 4 (fun h => Tropic.Step.zero q11) fun h => s z))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q17) (Tropic.fork q11 7 (fun h => Scale.R.val (Scale.res z.G q4) - Scale.R.val
                                       (Scale.res z.G q5)) fun h => Scale.R.val (Scale.res z.G q5))) (Tropic.fork q11 9 (fun h => Scale.R.val (Scale.res z.G q4)) (Tropic.fork q11 10 (fun h => q20) fun h => q8)))) (Tropic.fork q11 17
     (Tropic.fork q11 14 (Tropic.fork q11 12 (fun h => Tropic.Op.sub q11 q21 q20) (Tropic.fork q11 13 (fun h => q5) fun h => q5 + s z)) (Tropic.fork q11 15 (fun h => q8 + (q5 + s z)) (Tropic.fork q11 16 (fun h => Tropic.Op.sub q11 q4
     (q8 + (q5 + s z))) fun h => q4))) (Tropic.fork q11 20 (Tropic.fork q11 18 (fun h => tol) (Tropic.fork q11 19 (fun h => Tropic.Op.sub q11 q4 q25) fun h => q25)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h =>
     Tropic.Op.sub q11 q12 q24) fun h => q24) (Tropic.fork q11 23 (fun h => Tropic.Op.sub q11 q12 q23) fun h => q23)))) }
   have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl)
   have q28 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q27)
   have q34 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzNeg q11 q26 _ (@Tropic.Lin.radd q11 q26 _ _ (@Tropic.spot_intro q11 q26 19 _ 35 rfl rfl) q25 _ (Tropic.spot_intro q11 q26 20 q25 35 rfl rfl) q4 _
     (Tropic.spot_intro q11 q26 17 q4 35 rfl rfl) (@Tropic.Op.subRow q11 q4 q25)))
   have q36 := And.left (@And.right _ _ (@And.right _ _ (@dimensions z qi1)))
   have q37 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 q4 q25)) (Tropic.Op.eqSub q11 q4 q25) q36
   have q38 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q11 q26 19 _ 35 rfl rfl) (Tropic.Step.of_zero _ _ false q37)
   let q42 := Tropic.Step.two q11
   have q44 := Tropic.spot_intro q11 q26 23 (Tropic.Op.sub q11 q12 q23) 35 rfl rfl
   have q45 := @Iff.mp (1 ≤ q23) (Tropic.Good q11 true true (Tropic.Op.sub q11 q12 q23)) (Tropic.Op.leSub q11 q12 q23) (@And.left _ _ (@dimensions z qi1))
   have q49 := fun (q41 : ¬Tropic.Cmp q11 q42 q12 q23) => have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q26 24 q23 35 rfl rfl) q41 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 24))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q44 q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q26 _ q12 _ (@Tropic.Lin.radd q11 q26 _ _
     (@Tropic.spot_intro q11 q26 23 _ 35 rfl rfl) q23 _ (@Tropic.spot_intro q11 q26 24 q23 35 rfl rfl) q12 _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) (@Tropic.Op.subRow q11 q12 q23))) _ q46 :);
     (Tropic.Lin.finish q11 q26 true q12 true (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot
        (Nat.pow 35 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))))) q47 0
        (@Tropic.checked q11 q26 _ 35 rfl rfl) (Tropic.Step.pos_one q11) :)
   have q50 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q18)
   have q53 := @Iff.mp (1 ≤ q24) (Tropic.Good q11 true true (Tropic.Op.sub q11 q12 q24)) (Tropic.Op.leSub q11 q12 q24) (@And.left _ _ (@And.right _ _ (@dimensions z qi1)))
   have q54 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q11 q26 21 _ 35 rfl rfl) q53
   have q58 := fun (q51 : ¬Tropic.Promo q11 true q12 q24) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q26 22 q24 35 rfl rfl) q51 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 22))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q26 _ q12 _ (@Tropic.Lin.radd q11 q26 _ _
     (@Tropic.spot_intro q11 q26 21 _ 35 rfl rfl) q24 _ (@Tropic.spot_intro q11 q26 22 q24 35 rfl rfl) q12 _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) (@Tropic.Op.subRow q11 q12 q24))) _ q55 :);
     (Tropic.Lin.finish q11 q26 true q12 true (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot
        (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))))) q56 0
        (@Tropic.checked q11 q26 _ 35 rfl rfl) (Tropic.Step.pos_one q11) :)
   have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
   have q60 := Tropic.Step.cmp_link _ q42 _ _ q59 (Tropic.Step.cmp_z _ _ _ _ q18)
   have q63 := fun (q61 : ¬Tropic.Good q11 true false q24) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.sign_cover _ _ q61)
   have q64 := Tropic.Step.prod_sign q11 q23 q24 q25 rfl false false (trop_hnatCast (pad z)) (Classical.byContradiction q63)
   have q66 := fun (q40 : Tropic.Good q11 true true q25) => Tropic.Step.prod_nz q11 q23 q24 q25 rfl q50 q60 (Tropic.Step.sign_zero _ _ q64 q40)
   have q68 := fun (q33 : ¬Tropic.Promo q11 true q25 q4) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q26 17 q4 35 rfl rfl) q33 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 17))) q35 (Tropic.Pack.spot (Nat.pow 35 19)) q38 :); (Tropic.Lin.finish q11 q26 true q25 true (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.spot_intro q11 q26 20 q25 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q39) 0
                                                                         (@Tropic.checked q11 q26 _ 35 rfl rfl) q66 :)
   have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
   have q70 := Tropic.Step.cmp_link _ q42 _ _ q69 (Tropic.Step.prod_nz q11 q23 q24 q25 rfl q50 q60)
   have q71 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q26 17 q4 35 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) q15 q70 (Tropic.Mag.rootMark q11 q3)
   have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q26 _ (@Tropic.Lin.radd q11 q26 _ _ (@Tropic.spot_intro q11 q26 7 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 8 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 9 _ 35 rfl rfl)
     (@Tropic.Op.subRow q11 _ _))) _ (@Tropic.Lin.rzNeg q11 q26 _ (@Tropic.Lin.radd q11 q26 q20 _ (@Tropic.spot_intro q11 q26 10 q20 35 rfl rfl) q8 _ (@Tropic.spot_intro q11 q26 11 q8 35 rfl rfl) _ _
     (@Tropic.spot_intro q11 q26 7 _ 35 rfl rfl) (@Tropic.Op.subRow q11 _ q8)))
   have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q26 _ _ (@Tropic.spot_intro q11 q26 12 _ 35 rfl rfl) q20 _ (@Tropic.spot_intro q11 q26 10 q20 35 rfl rfl) q21 _ (@Tropic.spot_intro q11 q26 2 q21 35 rfl rfl)
     (@Tropic.Op.subRow q11 q21 q20)) _ (@Tropic.Lin.rzNeg q11 q26 _ (@Tropic.Lin.radd q11 q26 q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 4 _ 35 rfl rfl) q21 _
     (@Tropic.spot_intro q11 q26 2 q21 35 rfl rfl) (@Tropic.Op.subRow q11 q21 _)))
   have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q26 _ (@Tropic.Lin.radd q11 q26 q17 _ (@Tropic.spot_intro q11 q26 6 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 9 _ 35 rfl rfl) q4 _
     (Tropic.spot_intro q11 q26 17 q4 35 rfl rfl) (@Tropic.Op.subRow q11 q4 _))) _ (@Tropic.Lin.radd q11 q26 q19 _ (@Tropic.spot_intro q11 q26 0 q19 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 8 _ 35 rfl rfl) q5 _
     (@Tropic.spot_intro q11 q26 13 q5 35 rfl rfl) (@Tropic.Op.subRow q11 q5 _))
   have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q26 _ _ (@Tropic.spot_intro q11 q26 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 15 _ 35 rfl rfl) q4 _ (Tropic.spot_intro q11 q26 17 q4 35 rfl rfl)
     (@Tropic.Op.subRow q11 q4 _)) _ q81
   have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q26 _ (@Tropic.Lin.radd q11 q26 q5 _ (@Tropic.spot_intro q11 q26 13 q5 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 5 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q11 q26 14 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q26 q8 _ (@Tropic.spot_intro q11 q26 11 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q26 14 _ 35 rfl rfl) _ _
     (@Tropic.spot_intro q11 q26 15 _ 35 rfl rfl) rfl)) _ q82
   have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q79 _ q80) _ q83
   have q85 := Tropic.spot_intro q11 q26 4 (Tropic.Step.zero q11) 35 rfl rfl
   have q86 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q11))
   have q89 := Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q11 q26 _ (@Tropic.Lin.radd q11 q26 q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) _ _ q85 q21 _ (Tropic.spot_intro q11 q26 2 q21 35 rfl rfl)
     (@Tropic.Op.subRow q11 q21 _)))
   have q90 := Tropic.Lin.ofGood _ _ false q21 false _ _ q85 rfl
   have q112 := Tropic.spot_intro q11 q26 16 (Tropic.Op.sub q11 q4 (q8 + (q5 + s z))) 35 rfl rfl
   have q113 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q4 (q8 + (q5 + s z)))) (@Tropic.Op.leSub q11 q4 _) this
   have q132 := Tropic.checked q11 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
   have q156 := fun (q1 : ¬AlmostLE q3 q6 q8) => have q94 := (fun (q93 : ¬Tropic.Cmp q11 q3 q12 q21) => q1 (@Iff.mpr _ _ (@Iff.refl _) q93) :); have q95 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94)
     (Tropic.Step.cmp_z _ _ _ _ q18) :); have q97 := (fun (q88 : ¬Tropic.Cmp q11 q42 q21 q22) => have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) q88 :); have q92 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 35 4)) q90 (Tropic.Pack.spot (Nat.pow 35 3)) q91 :); (Tropic.Lin.finish q11 q26 false q21 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q11 q26 2 q21 35 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4))
     (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0 (@Tropic.checked q11 q26 _ 35 rfl rfl) q95 :) :); have q100 := (fun (q87 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q21 q20)) =>
     have q98 := (Tropic.Op.maxComp q11 q20 (Tropic.Step.zero q11) q87 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) q95 q98 :) :); have q101 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q100) :);
     have q102 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q11 q26 12 _ 35 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q85 q86) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 12))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q84) _ q103 :); have q106 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) q95 :);
     have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q11 q26 2 q21 35 rfl rfl) (Classical.byContradiction q94) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.rootMark q11 q3) :);
     have q110 := (fun (q105 : Tropic.Cmp q11 q42 q22 (s z)) => have q108 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q11 q26 q3 _ (@Tropic.Mag.weak q11 q26 q3 q42 q21 _ (Tropic.spot_intro q11 q26 2 q21 35 rfl rfl) q22 _
     (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) (Classical.byContradiction q97) q95 (@Tropic.Mag.twoMark q11 q3)) _ (@Tropic.Mag.weak q11 q26 q3 q42 q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) _ _ (Tropic.spot_intro q11 q26 5
     (s z) 35 rfl rfl) q105 q106 (@Tropic.Mag.twoMark q11 q3))) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 5 (s z) 35 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@And.right _ _ (@s_size z))) (Tropic.Step.cmp_link _ _ _ _ q105 q106) _ q108 (@Tropic.checked q11 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q11 q26 5 (s z) 35 rfl rfl) q110 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))
     (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q112 q113) :); have q119 := (fun (q115 : Tropic.Promo q11 false q22 q17) => have q116 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q115) q106 :);
     have q117 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q11 q26 q3 _ (@Tropic.Mag.weak q11 q26 q3 q42 q21 _ (Tropic.spot_intro q11 q26 2 q21 35 rfl rfl) q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl)
     (Classical.byContradiction q97) q95 (@Tropic.Mag.twoMark q11 q3)) _ (@Tropic.Mag.weak q11 q26 q3 q42 q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) q17 _ (Tropic.spot_intro q11 q26 6 q17 35 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q115) q106 (@Tropic.Mag.twoMark q11 q3))) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 6 q17 35 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) q18 q116 _ q117
     (@Tropic.checked q11 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :); have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q26 6 q17 35 rfl rfl) q119 :); have q127 := (fun
     (q124 : Tropic.Good q11 true true q22) => have q125 := (Tropic.Step.sign_zero _ q22 (Tropic.Op.maxY q11 q20 (Tropic.Step.zero q11)) q124 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) q95 q125 :) :);
     have q129 := (fun (q78 : ¬Tropic.Promo q11 true q22 q19) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q19 35 rfl rfl) q78 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 6)) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ q104 _ (Tropic.Lin.plus _ _ _ _ _ q114 _ q122) :); (Tropic.Lin.finish q11 q26 true q22 true (Tropic.Pack.spot
     (Nat.pow 35 3)) (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot
     (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 0)))))) q123 0 (@Tropic.checked q11 q26 _ 35 rfl rfl) q127 :) :); have q130 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129) :); have q131 := (Tropic.Mag.plus _ _ _ _ q107 _
     (@Tropic.Mag.plus q11 q26 q3 _ (@Tropic.Mag.weak q11 q26 q3 q42 q21 _ (Tropic.spot_intro q11 q26 2 q21 35 rfl rfl) q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) (Classical.byContradiction q97) q95 (@Tropic.Mag.twoMark q11 q3)) _
     (@Tropic.Mag.weak q11 q26 q3 q42 q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) q19 _ (Tropic.spot_intro q11 q26 0 q19 35 rfl rfl) q130 q106 (@Tropic.Mag.twoMark q11 q3))) :); have q134 := (fun
     (q13 : ¬Tropic.Good q11 false false q5) => have q31 := (fun (q29 : Tropic.Good q11 false false tol) => q13 (Tropic.Step.prod_left q11 tol q4 q5 rfl q29) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q26 18 tol 35 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) mod q31 (Tropic.Mag.rootMark q11 q3) :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q26 q3 _
     (@Tropic.Mag.ofMul q11 q26 tol _ (Tropic.spot_intro q11 q26 18 tol 35 rfl rfl) q4 _ (@Tropic.spot_intro q11 q26 17 q4 35 rfl rfl) q5 _ (@Tropic.spot_intro q11 q26 13 q5 35 rfl rfl) rfl q13)) _ q71 :);
     have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q32) _ q72 :); have q75 := (fun (q14 : ¬Tropic.Cmp q11 q3 q5 q12) => have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 1 q12 35 rfl rfl) _ _
     (@Tropic.spot_intro q11 _ 13 q5 35 rfl rfl) q14 (Tropic.Step.cmp_z _ _ _ _ q18) _ q73 (@Tropic.checked q11 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :); have q76 := (Tropic.Op.impApp _ _ (@Scale.res_approx q2 q5)
     (Classical.byContradiction q75) :); have q77 := (@Iff.mp _ (¬Tropic.Cmp q11 q3 q12 q19) (@Iff.refl _) q76 :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q19 35 rfl rfl) _ _
     (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) q77 (Tropic.Step.cmp_link _ q42 _ _ q130 q106) _ q131 q132 :); (Tropic.Mag.finish _ _ q133 :) :); have q136 := (fun (q9 : ¬Tropic.Cmp q11 q3 q5 q12) => Tropic.Step.cmp_z _ _ _ _ q9
     (Classical.byContradiction q134) :); have q137 := (Tropic.Op.impApp _ _ (@Scale.res_approx q2 q5) (Classical.byContradiction q136) :); have q138 := (@Iff.mp _ (¬Tropic.Cmp q11 q3 q12 q19) (@Iff.refl _) q137 :); have q151 := (fun
     (q140 : ¬Tropic.Promo q11 true q22 q19) => have q143 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q19 35 rfl rfl) q140 :); have q147 := (fun (q141 : ¬Tropic.Promo q11 false q22 q17) =>
     have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q26 6 q17 35 rfl rfl) q141 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 6)) q142 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 0))) q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ _ q104 _ (Tropic.Lin.plus _ _ _ _ _ q114 _ q144) :); (Tropic.Lin.finish q11 q26 true q22 true (Tropic.Pack.spot (Nat.pow 35 3))
     (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7))
     (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 0)))))) q145 0 (@Tropic.checked q11 q26 _ 35 rfl rfl) q127 :) :); have q148 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147) :); have q149 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q11 q26 q3 _
     (@Tropic.Mag.weak q11 q26 q3 q42 q21 _ (Tropic.spot_intro q11 q26 2 q21 35 rfl rfl) q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) (Classical.byContradiction q97) q95 (@Tropic.Mag.twoMark q11 q3)) _
     (@Tropic.Mag.weak q11 q26 q3 q42 q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) q17 _ (Tropic.spot_intro q11 q26 6 q17 35 rfl rfl) q148 q106 (@Tropic.Mag.twoMark q11 q3))) :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q26 6 q17 35 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) q18 (Tropic.Step.cmp_link _ q42 _ _ q148 q106) _ q149 (@Tropic.checked q11 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q150 :) :);
     have q153 := (fun (q139 : Tropic.Good q11 false false q19) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q151) (Tropic.Step.of_zero q11 q19 true q139) :); have q154 := (Tropic.Mag.plus _ _ _ _ q107 _
     (@Tropic.Mag.plus q11 q26 q3 _ (@Tropic.Mag.weak q11 q26 q3 q42 q21 _ (Tropic.spot_intro q11 q26 2 q21 35 rfl rfl) q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) (Classical.byContradiction q97) q95 (@Tropic.Mag.twoMark q11 q3)) _
     (@Tropic.Mag.weak q11 q26 q3 q42 q22 _ (Tropic.spot_intro q11 q26 3 q22 35 rfl rfl) q19 _ (Tropic.spot_intro q11 q26 0 q19 35 rfl rfl) (@Tropic.Step.promo_cmp q11 q22 q19 _ (Classical.byContradiction q151)) q106
     (@Tropic.Mag.twoMark q11 q3))) :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q26 0 q19 35 rfl rfl) _ _ (Tropic.spot_intro q11 q26 1 q12 35 rfl rfl) q138 q153 _ q154 q132 :); (Tropic.Mag.finish _ _ q155 :)
   exact Classical.byContradiction q156)

/-- Scalar action on hall, zero for invalids. -/
def button (s : z.Scalar) : z.hall m ⟶ₕ z.hall m :=
  if z.Admits s then (z.hall m).byMap (z.hall m) (z.slot s) else 0

set_option maxRecDepth 100000 in
theorem legal_button : Legal (z.button m) := by unfold button; (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1
                                                                         let q5 := Scalar z
                                                                         let q7 := fun (ρ : (_ : PUnit.{1}) × Housing.Env) => Housing.Stock ρ.2.d
                                                                         let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
                                                                         let q9 := Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) q7 (Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) q7 q8) q8 (stock z)
                                                                         let q13 := input z
                                                                         have q14 := FQ.Input.instLightGMarks q13
                                                                         let q15 := hall z m
                                                                         have q24 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Production)))
                                                                         have q28 := @Hom.instAllLegal q13.G (FQ.Input.sig q13) m.C q15 q15
                                                                         have q31 := @instWholeHall _ qi1 m
                                                                         exact fun (q1 : Probe) => have q30 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) =>
                                                                           have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q7)))) q9 q2 :); have q11 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                           Housing.Stock.Scalar ρ.2) (fun i => Transfer.Prog.readType (Sigma q7) (fun ρ => Housing.Stock.Scalar ρ.2) q9) _ _ q10 q6 :);
                                                                           have q12 := (Transfer.Prog.plot_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) q11 :); have q16 := (@legal_auto _ _ _ (@Obj.instAllLegal q13.G
                                                                           (FQ.Input.sig q13) m.C) q15 q2 :); have q17 := (Plot.app (@legal_byMap q13.G (FQ.Input.sig q13) m.C q2) q16 :); have q19 := (fun (q18 : NSA.Obj.El q2.obj) =>
                                                                           @instWholeHall _ qi1 m :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q17 q16) q19 (plot_proof q19) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ q20 q19
                                                                           (plot_proof q19) :); have q23 := (fun (q22 : NSA.Obj.El q2.obj) => @slot._proof_1 _ qi1 (q4 q22) :); have q25 := (@legal_auto _ _ _ q24
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) q2 :); have q26 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                           Housing.Stock.Scalar ρ.2.stock) q25 q6 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun i => slot z (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :);
                                                                           (@plot_ite _ _ _ _ (fun i => Admits z (q4 i)) _ _ _ q12 q27 (@legal_auto _ _ _ q28 0 q2) :) :);
                                                                           (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Hom q15 q15) (internalSpace Dyn) m.C.zoneSpace (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                                                              Hom.instLawZoneSpace) (fun i s => if Admits z s then byMap q15 q15 (slot z s) else 0) q30 :))

theorem button_eq {s} (hs : z.Admits s) :
    z.button m s = (z.hall m).byMap (z.hall m) (z.slot s) := if_pos hs

theorem button_invalid {s} (hs : ¬ z.Admits s) : z.button m s = 0 := if_neg hs

end OAI.NumberTheory.EllipticRank.Casting.Performance
