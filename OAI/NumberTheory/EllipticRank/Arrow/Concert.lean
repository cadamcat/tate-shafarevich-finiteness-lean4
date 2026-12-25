-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.EllipticRank.Arrow.Steps
public import OAI.NumberTheory.EllipticRank.Arrow.Round
public import OAI.NumberTheory.EllipticRank.Arrow.Curtain

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

abbrev Key := Housing.Action.Key z.env z.stock

/-- Action on hall. Below: all operators commute with lane action,
preserve sharp masks, and have graph height zero. -/
def concert : Housing.Action z.env z.stock (z.hall m) where
  scalar := z.button m
  gate := z.play m
  legal_scalar := z.legal_button m
  legal_gate := z.legal_play m
  identity := z.button_id m
  mul := z.button_mul m
  add_scalar ha hb h := z.button_add m ha hb (by (suffices q0 : ∀ (capture : Production) {a b : Housing.Stock.Scalar capture.stock}, Housing.Scalar capture.stock (a + b) → Housing.Scalar capture.stock (a + b) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 qi2
                                                     let q6 := env z
                                                     let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty q6
                                                     let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q9
                                                     let q11 := stock z
                                                     let q17 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env)
                                                       (fun ρ => Housing.Stock ρ.2.d) q10 q9 q11)
                                                     have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                       (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q4 :); have q7 := (Transfer.Prog.models_push _
                                                       (fun ρ => Housing.Env) (fixed Housing.Env) _ q6 _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (stock._proof_1 z) _ q4 :); have q12 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10 q9 q11 (fun i =>
                                                       ⟨PUnit.unit, (q2 i).dial.toEnv⟩) (fun i => (q2 i).stock) q7 q8 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q12 :); have q48 := (fun
                                                       (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q14.run i)).stock) (q16 : Rep q14.stage qi1 q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Housing.Env) (fixed Housing.Env) _ q6 _ (fun i => (q2 (q14.run i)).dial.toEnv) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _
                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 _ _ z.p q2 q3 q14))) :); have q19 := (Transfer.Prog.models_push _
                                                       (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (stock._proof_1 z) _ q19 :); have q21 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10 q9 q11 (fun i => ⟨PUnit.unit, (q2
                                                       (q14.run i)).dial.toEnv⟩) (fun i => (q2 (q14.run i)).stock) q18 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q21 :); have q47 := (fun
                                                       (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q14.run (q23.run i))).stock) (q25 : Rep q23.stage qi2 q24) => have q26 := (Transfer.Prog.models_push _
                                                       (fun ρ => Housing.Env) (fixed Housing.Env) _ q6 _ (fun i => (q2 (q14.run (q23.run i))).dial.toEnv) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                       (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q14) q23))) :);
                                                       have q27 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
                                                       (Rep.reidx q3 q14) q23) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q27 :); have q29 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Housing.Env)
                                                       (fun ρ => Housing.Stock ρ.2.d) q10 q9 q11 (fun i => ⟨PUnit.unit, (q2 (q14.run (q23.run i))).dial.toEnv⟩) (fun i => (q2 (q14.run (q23.run i))).stock) q26 q28 :);
                                                       have q30 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q17 _ qi1 _ (fun i => q15 (q23.run i)) q29 (@Rep.reidx _ q17 _ qi1 q15 q16 q23) :);
                                                       have q31 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.1.2) q17 _ qi2 _ q24 q30 q25 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.1.2
                                                       (ρ.1.2 + ρ.2)) _ _ q31 :); have q46 := (fun (q33 : Reidx q23.stage) (q34 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q14.run (q23.run (q33.run i)))).stock (q15 (q23.run
                                                       (q33.run i)) + q24 (q33.run i))) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ q6 _ (fun i => (q2 (q14.run (q23.run (q33.run i)))).dial.toEnv)
                                                       (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
                                                       (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q14) q23) q33))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                       (fixed Production) _ z.p _ (fun i => q2 (q14.run (q23.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q23) q33) :);
                                                       have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q36 :); have q38 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                       Housing.Stock ρ.2.d) q10 q9 q11 (fun i => ⟨PUnit.unit, (q2 (q14.run (q23.run (q33.run i)))).dial.toEnv⟩) (fun i => (q2 (q14.run (q23.run (q33.run i)))).stock) q35 q37 :);
                                                       have q39 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q17 _ qi1 _ (fun i => q15 (q23.run (q33.run i))) q38 (@Rep.reidx _ q17 _ qi1 _
                                                       (@Rep.reidx _ q17 _ qi1 q15 q16 q23) q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.1.2) q17 _ qi2 _ (fun i => q24 (q33.run i)) q39
                                                       (Rep.reidx q25 q33) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Housing.Stencil.Plus._proof_1 q6 q11 qi1 qi2) _ q40 :); have q42 := (@Transfer.Prog.models_push q33.stage
                                                       ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                       Housing.Stock ρ.2.d) q10 q9 q11) (plus z qi1 qi2) (fun i => ⟨⟨PUnit.unit, (q2 (q14.run (q23.run (q33.run i)))).dial.toEnv⟩, (q2 (q14.run (q23.run (q33.run i)))).stock⟩) (fun i => q15
                                                       (q23.run (q33.run i)) + q24 (q33.run i)) q38 q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q42 :); have q45 := (Transfer.finish (Admits z
                                                       (plus z qi1 qi2)) _ q43 (fun (q44 : ShelfModel.Sample) => q0 _ (q34 q44)) :); (Transfer.doneBase q33.stage _ q45 :) :); (Transfer.dischargeProof _ _ _ h _ q32 q46 :) :);
                                                       (Transfer.discharge _ _ _ _ _ q22 q47 :) :); (Transfer.discharge _ _ _ _ _ q13 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q49 :)
                                                     exact Transfer.doneClose _ _ q51); rename_i qc1 qc0; clear qc1 qc0 ha hb h; intro capture _ _ h); exact h)
  add_gate ha hb h := z.play_sum m ha hb (by (suffices q0 : ∀ (capture : Production) {a b : Housing.Stock.Table capture.stock}, Housing.Gate capture.stock (a + b) → Housing.Gate capture.stock (a + b) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 qi2
                                                 let q6 := env z
                                                 let q9 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty q6
                                                 let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q9
                                                 let q11 := stock z
                                                 let q17 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                   Housing.Stock ρ.2.d) q10 q9 q11)
                                                 have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                   (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q4 :); have q7 := (Transfer.Prog.models_push _
                                                   (fun ρ => Housing.Env) (fixed Housing.Env) _ q6 _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (stock._proof_1 z) _ q4 :); have q12 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10 q9 q11 (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩)
                                                   (fun i => (q2 i).stock) q7 q8 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q12 :); have q48 := (fun (q14 : Reidx q1)
                                                   (q15 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q14.run i)).stock) (q16 : Rep q14.stage qi1 q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env)
                                                   (fixed Housing.Env) _ q6 _ (fun i => (q2 (q14.run i)).dial.toEnv) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _
                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 _ _ z.p q2 q3 q14))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Production) (fixed Production) _ z.p _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (stock._proof_1 z) _ q19 :); have q21 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10 q9 q11 (fun i => ⟨PUnit.unit, (q2
                                                   (q14.run i)).dial.toEnv⟩) (fun i => (q2 (q14.run i)).stock) q18 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q21 :); have q47 := (fun
                                                   (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q14.run (q23.run i))).stock) (q25 : Rep q23.stage qi2 q24) => have q26 := (Transfer.Prog.models_push _
                                                   (fun ρ => Housing.Env) (fixed Housing.Env) _ q6 _ (fun i => (q2 (q14.run (q23.run i))).dial.toEnv) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                   (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q14) q23))) :);
                                                   have q27 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
                                                   (Rep.reidx q3 q14) q23) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q27 :); have q29 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Housing.Env)
                                                   (fun ρ => Housing.Stock ρ.2.d) q10 q9 q11 (fun i => ⟨PUnit.unit, (q2 (q14.run (q23.run i))).dial.toEnv⟩) (fun i => (q2 (q14.run (q23.run i))).stock) q26 q28 :);
                                                   have q30 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q17 _ qi1 _ (fun i => q15 (q23.run i)) q29 (@Rep.reidx _ q17 _ qi1 q15 q16 q23) :);
                                                   have q31 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.2) q17 _ qi2 _ q24 q30 q25 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.1.2
                                                   (ρ.1.2 + ρ.2)) _ _ q31 :); have q46 := (fun (q33 : Reidx q23.stage) (q34 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q14.run (q23.run (q33.run i)))).stock (q15 (q23.run
                                                   (q33.run i)) + q24 (q33.run i))) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ q6 _ (fun i => (q2 (q14.run (q23.run (q33.run i)))).dial.toEnv)
                                                   (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
                                                   (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q14) q23) q33))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                   (fixed Production) _ z.p _ (fun i => q2 (q14.run (q23.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q23) q33) :);
                                                   have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q36 :); have q38 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                   Housing.Stock ρ.2.d) q10 q9 q11 (fun i => ⟨PUnit.unit, (q2 (q14.run (q23.run (q33.run i)))).dial.toEnv⟩) (fun i => (q2 (q14.run (q23.run (q33.run i)))).stock) q35 q37 :);
                                                   have q39 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q17 _ qi1 _ (fun i => q15 (q23.run (q33.run i))) q38 (@Rep.reidx _ q17 _ qi1 _
                                                   (@Rep.reidx _ q17 _ qi1 q15 q16 q23) q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.2) q17 _ qi2 _ (fun i => q24 (q33.run i)) q39
                                                   (Rep.reidx q25 q33) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Housing.Stencil.Sum._proof_1 q6 q11 qi1 qi2) _ q40 :); have q42 := (@Transfer.Prog.models_push q33.stage
                                                   ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                   Housing.Stock ρ.2.d) q10 q9 q11) (sum z qi1 qi2) (fun i => ⟨⟨PUnit.unit, (q2 (q14.run (q23.run (q33.run i)))).dial.toEnv⟩, (q2 (q14.run (q23.run (q33.run i)))).stock⟩) (fun i => q15
                                                   (q23.run (q33.run i)) + q24 (q33.run i)) q38 q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q42 :); have q45 := (Transfer.finish (Valid z
                                                   (sum z qi1 qi2)) _ q43 (fun (q44 : ShelfModel.Sample) => q0 _ (q34 q44)) :); (Transfer.doneBase q33.stage _ q45 :) :); (Transfer.dischargeProof _ _ _ h _ q32 q46 :) :);
                                                   (Transfer.discharge _ _ _ _ _ q22 q47 :) :); (Transfer.discharge _ _ _ _ _ q13 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q49 :)
                                                 exact Transfer.doneClose _ _ q51); rename_i qc1 qc0; clear qc1 qc0 ha hb h; intro capture _ _ h); exact h)
  post := z.play_post m
  pre := z.play_pre m
  missing := z.play_missing m
  square := z.play_square m

abbrev strike := (z.concert m).atKey

theorem strike_lane (k : z.Key) (a) :
    (z.channel m a).comp (z.strike m k) = (z.strike m k).comp (z.channel m a) :=
  match k with
  | .inl u => z.button_lane m u a
  | .inr t => z.play_lane m t a

theorem strike_keeps (k : z.Key) {u} (sharp : z.Sharp u) :
    let X := z.line m (z.mask u)
    ((z.strike m k).prod (z.strike m k)).image X ≤ X :=
  match k with
  | .inl s => z.button_keeps m s sharp
  | .inr t => z.play_keeps m t sharp

private theorem wire_zero (i) :
    m.ht ((z.hall m).byMap (z.hall m) i).graph.zone = 0 := by
  apply (m.ht_isWeight.nonneg _).antisymm'
  exact (Hom.weight_byMap i m.ht_isWeight).trans_eq (z.ht_hall m)

theorem ht_strike (k : z.Key) :
    m.ht (z.strike m k).graph.zone = 0 := by
  cases k with
  | inl u =>
    change m.ht (z.button m u).graph.zone = 0
    unfold button; split
    · exact z.wire_zero m _
    · exact z.wire_zero m 0
  | inr a =>
    change m.ht (z.play m a).graph.zone = 0
    by_cases ha : z.Valid a
    · rw [z.graph_play m ha]
      apply (m.ht_isWeight.nonneg _).antisymm'
      change m.ht (z.inscription m _) ≤ 0
      have := z.ht_inscription m (z.gate a)
      rw [cost_gate] at this
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q2 := FQ.Input.instLightGMarks (input z)
       let q3 := m.ht (inscription z m (gate z a))
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := Scale.R.val q3
       let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q7 (@Scale.R.val ((input z).G) 0)
       let q9 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => max (q7 - 0) 0) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q8)) (Tropic.fork q6 3 (fun h => q7) (Tropic.fork q6 4 (fun h =>
         Tropic.Step.zero q6) fun h => Tropic.Op.sub q6 (max (q7 - 0) 0) q8)) }
       have q10 := Tropic.spot_intro q6 q9 4 (Tropic.Step.zero q6) 11 rfl rfl
       have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q6 q9 3 q7 11 rfl rfl) (Tropic.Op.subRow q6 q7 (Tropic.Step.zero q6))
       have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 5 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 0 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q8))
       have q13 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
       have q14 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
       have q15 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q14)
       have q17 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q6 q9 5 _ 11 rfl rfl) (Tropic.Op.maxX q6 q8 (Tropic.Step.zero q6))
       let q27 := Tropic.Step.two q6
       have q28 := Tropic.spot_intro q6 q9 1 (Tropic.Step.one q6) 11 rfl rfl
       let q30 := Scale.v (input z).G
       have q39 := Tropic.checked q6 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) 1))) 11 rfl rfl
       have q44 := Tropic.spot_intro q6 q9 0 (max (q7 - 0) 0) 11 rfl rfl
       have q45 := @Iff.mp _ (¬Tropic.Cmp q6 q30 (Tropic.Step.one q6) (max (q7 - 0) 0)) (@Iff.refl _) this
       have q46 := Tropic.checked q6 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
       have q48 := fun (q1 : ¬q3 ≤ 0) => have q20 := (fun (q19 : Tropic.Good q6 true true q7) => q1 (@Iff.mpr _ _ (@RTrop.le _ q3 _) q19) :); have q22 := (fun (q4 : ¬Tropic.Promo q6 true q7 (max (q7 - 0) 0)) =>
         have q16 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q9 0 _ 11 rfl rfl) q4 :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q16 (Tropic.Pack.spot (Nat.pow 11 5)) q17 :);
         (Tropic.Lin.finish q6 q9 true q7 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q6 _ 3 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 5))))
         (Tropic.Lin.plus _ _ _ _ _ q15 _ q18) 0 (@Tropic.checked q6 q9 _ 11 rfl rfl) q20 :) :); have q23 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22) :); have q26 := (fun (q24 : Tropic.Good q6 false false q7) =>
         have q25 := (@Iff.mpr _ (Tropic.Good q6 true true q7) (@RTrop.le ((input z).G) q3 0) (Tropic.Step.of_zero q6 q7 true q24) :); (q1 q25 :) :); have q32 := (fun (q29 : ¬Tropic.Cmp q6 q30 (Tropic.Step.one q6) q8) => @Iff.mp _
         (¬¬Grow q30 1 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ q3 _) (@Iff.mpr _ _ (@Iff.refl _) q26)) (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _
         (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) (Classical.byContradiction q32) (@Tropic.Step.cmp_z q6 q30 _ _ (@Iff.mp _ _ (@Iff.refl _) this)) (Tropic.Mag.rootMark q6 q30) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q32) (@Tropic.Step.cmp_z q6 q30 _ _ (@Iff.mp _ _ (@Iff.refl _) this)) :); have q41 := (fun (q34 : ¬Tropic.Cmp q6 q27 q8 q7) => have q36 := (Tropic.Lin.ofSmall _ _ false _ true _ _
         (Tropic.spot_intro q6 q9 3 q7 11 rfl rfl) q34 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q10 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 3))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q9 _ q8 _ (@Tropic.Lin.rzNeg q6 q9 _ q11)) _ q37 :); (Tropic.Lin.finish q6 q9 false q8 true (Tropic.Pack.spot (Nat.pow 11 2))
         (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q38 0 q39 q35 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q6 q9 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q9 3 q7 11 rfl rfl) (Classical.byContradiction q41) q35 (Tropic.Mag.twoMark q6 q30) :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q9 q30 q27 q7 _
         (Tropic.spot_intro q6 q9 3 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q9 0 _ 11 rfl rfl) q23 q26 (@Tropic.Mag.twoMark q6 q30)) _ q42 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q28 q45
         (Tropic.Step.cmp_link _ q27 _ _ q23 q26) _ (Tropic.Mag.plus _ _ _ _ q33 _ q43) q46 :); (Tropic.Mag.finish _ _ q47 :)
       exact Classical.byContradiction q48)
    · rw [z.play_invalid m ha]
      exact z.wire_zero m 0

end OAI.NumberTheory.EllipticRank.Casting.Performance
