-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Solo
public import OAI.NumberTheory.EllipticRank.Arrow.Subaction
public import OAI.NumberTheory.EllipticRank.Housing.Closure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

def identity : z.Scalar := Housing.Stencil.Identity z.env z.stock
def mul (u v : z.Scalar) : z.Scalar := Housing.Stencil.Mul z.env z.stock u v
def plus (u v : z.Scalar) : z.Scalar := Housing.Stencil.Plus z.env z.stock u v

theorem button_id :
    z.button m z.identity = .id _ := by
  have : z.Admits z.identity := by (suffices q0 : ∀ (capture : Production), Housing.Scalar capture.stock (Housing.Stock.identity capture.stock) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
                                       let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q8
                                       have q11 := Housing.Stencil.Identity._proof_1 (env z) (stock z)
                                       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                         (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                         Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q4 :);
                                         have q10 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q9 q8 (stock z) (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩) (fun i => (q2 i).stock) q6 q7 :);
                                         have q12 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) (Transfer.Prog.readType
                                         ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q9 q8 (stock z)))
                                         (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q9 q8 (stock z)) (identity z) (fun i => ⟨⟨PUnit.unit, (q2 i).dial.toEnv⟩, (q2 i).stock⟩) (fun i =>
                                         Housing.Stock.identity (q2 i).stock) q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q10) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q12 :);
                                         have q15 := (Transfer.finish (Admits z (identity z)) _ q13 (fun (q14 : ShelfModel.Sample) => q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q16 :)
                                       exact Transfer.doneClose _ _ q18); intro capture); exact Housing.Scalar.identity
  have e : z.slot z.identity = Knobs.id _ := by (suffices q0 : ∀ (P : Production), Eq (α := Shape.Hom (g := (Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P)))
                                                   (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) (Housing.Stock.identity P.stock)) LinearMap.id from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    have q7 := Housing.Stencil.Identity._proof_1 (env z) (stock z)
                                                    have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q24 := (fun (q4 : Reidx q1)
                                                      (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                                      (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run i)).dial.toEnv) (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (stock._proof_1 z) _ q6 :); have q11 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.readType
                                                      ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)))
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run i)).dial.toEnv⟩) (fun i => (q2
                                                      (q4.run i)).stock) q9 q10 :); have q12 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Stock.Scalar ρ.2.stock) (Scalar z)
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (identity z) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Housing.Stock.identity (q2
                                                      (q4.run i)).stock) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q11) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 _ qi1 (identity z)) _ q12 :);
                                                      have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                                      have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i =>
                                                      Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q6 :);
                                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q4.run i)).toScenery (Production.shard (q2
                                                      (q4.run i)))) q16 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_1 (input z) (padWire z)) _ q18 :); have q20 := (Transfer.tr_eq _ (fun
                                                      (i : ShelfModel.Sample) => Shape.Hom (g := (Production.frame (q2 (q4.run i))).g) (Scenery.Stereo (q2 (q4.run i)).toScenery (Production.shard (q2 (q4.run i)))) (Scenery.Stereo (q2
                                                      (q4.run i)).toScenery (Production.shard (q2 (q4.run i))))) (slot z (identity z)) (@Knobs.id ((FQ.Input.sig (input z)).toKnobs) (padWire z)) _ _ q13 q19 :); have q22 := (fun
                                                      (q21 : ShelfModel.Sample) => q0 (q2 (q4.run q21)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                      (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q26 :)
                                                    exact Transfer.doneClose _ _ q28); intro P); exact P.stage.slotMul_identity _
  rw [z.button_eq m this,e]
  exact byMap_id _

theorem button_mul {u v} (hu : z.Admits u) (hv : z.Admits v) :
    z.button m (z.mul u v) = (z.button m u).comp (z.button m v) := by
  have h : z.Admits (z.mul u v) := by (suffices q0 : ∀ (capture : Production) {u : Housing.Stock.Scalar capture.stock}, Housing.Scalar capture.stock u → ∀ {v : Housing.Stock.Scalar capture.stock}, Housing.Scalar capture.stock v → Housing.Scalar capture.stock
                                         (Housing.Stock.mul capture.stock u v) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q6 := fixed Housing.Env
                                          let q7 := env z
                                          let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) q6 Transfer.Prog.empty q7
                                          let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10
                                          let q12 := stock z
                                          let q22 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                            Housing.Stock ρ.2.d) q11 q10 q12)
                                          have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                            (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q4 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Housing.Env) q6 _ q7 _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q4 :);
                                            have q13 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩) (fun i => (q2 i).stock) q8 q9 :);
                                            have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q13 :); have q57 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2
                                            (q15.run i)).stock) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run i)).dial.toEnv)
                                            (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q15.stage)
                                            (@Rep.reidx q1 _ _ z.p q2 q3 q15))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                            (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q19 :); have q21 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                            Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run i)).dial.toEnv⟩) (fun i => (q2 (q15.run i)).stock) q18 q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Housing.Stock.Scalar ρ.2) q22 _ u _ q16 q21 q17 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q23 :); have q56 := (fun (q25 : Reidx q15.stage)
                                            (q26 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q15.run (q25.run i))).stock (q16 (q25.run i))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2
                                            (q15.run (q25.run i))).dial.toEnv) (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
                                            (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q15) q25))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
                                            (q15.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q15) q25) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q28 :);
                                            have q30 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q25.run i))).dial.toEnv⟩)
                                            (fun i => (q2 (q15.run (q25.run i))).stock) q27 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q30 :); have q55 := (fun (q32 : Reidx q25.stage)
                                            (q33 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q15.run (q25.run (q32.run i)))).stock) (q34 : Rep q32.stage v q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run (q25.run (q32.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _
                                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q15) q25) q32))) :);
                                            have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q15.run (q25.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
                                            (Rep.reidx (Rep.reidx q3 q15) q25) q32) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q36 :); have q38 := (@Transfer.Prog.models_push q32.stage
                                            ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q25.run (q32.run i)))).dial.toEnv⟩) (fun i => (q2 (q15.run (q25.run
                                            (q32.run i)))).stock) q35 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q22 _ v _ q33 q38 q34 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                            Housing.Scalar ρ.1.2 ρ.2) _ _ q39 :); have q54 := (fun (q41 : Reidx q32.stage) (q42 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q15.run (q25.run (q32.run (q41.run i))))).stock (q33
                                            (q41.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run (q25.run (q32.run (q41.run i))))).dial.toEnv)
                                            (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q41.stage)
                                            (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q32) q41))) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _
                                            (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q32) q41)) :);
                                            have q45 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q25.run (q32.run
                                            (q41.run i))))).dial.toEnv⟩) (fun i => (q2 (q15.run (q25.run (q32.run (q41.run i))))).stock) q43 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q22 _ u _
                                            (fun i => q16 (q25.run (q32.run (q41.run i)))) q45 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q25) q32) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Housing.Stock.Scalar ρ.1.2) q22 _ v _ (fun i => q33 (q41.run i)) q46 (@Rep.reidx _ _ _ v q33 q34 q41) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (Housing.Stencil.Mul._proof_1 q7 q12 u v) _ q47 :); have q49 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ =>
                                            Housing.Stock.Scalar ρ.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12) (mul z u v) (fun i => ⟨⟨PUnit.unit, (q2 (q15.run (q25.run (q32.run
                                            (q41.run i))))).dial.toEnv⟩, (q2 (q15.run (q25.run (q32.run (q41.run i))))).stock⟩) (fun i => Housing.Stock.mul (q2 (q15.run (q25.run (q32.run (q41.run i))))).stock (q16 (q25.run (q32.run
                                            (q41.run i)))) (q33 (q41.run i))) q45 q48 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q49 :); have q52 := (fun (q51 : ShelfModel.Sample) => q0 _ (q26
                                            (q32.run (q41.run q51))) (q42 q51) :); (Transfer.doneBase q41.stage _ (Transfer.finish (Admits z (mul z u v)) _ q50 q52) :) :); (Transfer.dischargeProof _ _ _ hv _ q40 q54 :) :);
                                            (Transfer.discharge _ _ (Scalar z) _ _ q31 q55 :) :); (Transfer.dischargeProof _ _ _ hu _ q24 q56 :) :); (Transfer.discharge _ _ (Scalar z) _ _ q14 q57 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q58 :)
                                          exact Transfer.doneClose _ _ q60); clear u v hu hv; intro capture u hu v hv); exact hu.mul hv
  have e : z.slot (z.mul u v) = (z.slot u).comp (z.slot v) := by
    (suffices q0 : ∀ (P : Production) {u : Housing.Stock.Scalar P.stock}, Housing.Scalar P.stock u → ∀ {v : Housing.Stock.Scalar P.stock}, Housing.Scalar P.stock v → Housing.Scalar P.stock (Housing.Stock.mul P.stock u v) → Stage.slotMul
       (Scenery.stage P.toScenery) (Production.shard P) (Housing.Stock.mul P.stock u v) = Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) u ∘ₗ Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) v from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := fixed Production
        let q9 := fixed Housing.Env
        let q10 := env z
        let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) q9 Transfer.Prog.empty q10
        let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q13
        let q15 := stock z
        let q25 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15)
        let q52 := mul z u v
        let q67 := padWire z
        have q68 := @FQ.Input.knobs._proof_3 (input z) q67 q67 q67 (slot z u) (slot z v)
        let q77 := FQ.Input.Map (input z) q67 q67
        have q95 := fun (q1 : ShelfModel.Stage) => have q93 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q91 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q7 :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run i)).dial.toEnv) (@Transfer.Prog.models_empty q5.stage) q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (stock._proof_1 z) _ q7 :); have q16 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run i)).dial.toEnv⟩) (fun i => (q2
          (q5.run i)).stock) q11 q12 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q16 :); have q90 := (fun (q18 : Reidx q5.stage) (q19 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q5.run
          (q18.run i))).stock) (q20 : Rep q18.stage u q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run i))).dial.toEnv) (@Transfer.Prog.models_empty q18.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx q3 q5) q18))) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q5) q18) :);
          have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q22 :); have q24 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2
          (q5.run (q18.run i))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run i))).stock) q21 q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q25 _ u _ q19 q24 q20 :);
          have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q26 :); have q89 := (fun (q28 : Reidx q18.stage) (q29 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q5.run (q18.run (q28.run i)))).stock (q19
          (q28.run i))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q28.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9
          (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q18) q28))) :); have q31 := (Transfer.Prog.models_push _
          (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q28) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
          (stock._proof_1 z) _ q31 :); have q33 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q28.run i)))).dial.toEnv⟩)
          (fun i => (q2 (q5.run (q18.run (q28.run i)))).stock) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q33 :); have q88 := (fun (q35 : Reidx q28.stage)
          (q36 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q5.run (q18.run (q28.run (q35.run i))))).stock) (q37 : Rep q35.stage v q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2
          (q5.run (q18.run (q28.run (q35.run i))))).dial.toEnv) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
          (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q28) q35))) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q28) q35)) :); have q40 := (@Transfer.Prog.models_push q35.stage
          ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q28.run (q35.run i))))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q28.run
          (q35.run i))))).stock) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q25 _ v _ q36 q40 q37 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q41 :);
          have q87 := (fun (q43 : Reidx q35.stage) (q44 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q5.run (q18.run (q28.run (q35.run (q43.run i)))))).stock (q36 (q43.run i))) => have q45 := (Transfer.Prog.rep_read _ _ _ _ _
          (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q28) q35) q43)) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q28.run (q35.run (q43.run i)))))).dial.toEnv) (@Transfer.Prog.models_empty q43.stage) q45 :);
          have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q18) q28) q35) q43)) :); have q48 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run
          (q28.run (q35.run (q43.run i)))))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q28.run (q35.run (q43.run i)))))).stock) q46 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q25 _ u _ (fun i =>
          q19 (q28.run (q35.run (q43.run i)))) q48 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q19 q20 q28) q35) q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.1.2) q25 _ v _ (fun i =>
          q36 (q43.run i)) q49 (@Rep.reidx _ _ _ v q36 q37 q43) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Housing.Stencil.Mul._proof_1 q10 q15 u v) _ q50 :); have q53 := (@Transfer.Prog.models_push q43.stage
          ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15) q52 (fun i => ⟨⟨PUnit.unit, (q2
          (q5.run (q18.run (q28.run (q35.run (q43.run i)))))).dial.toEnv⟩, (q2 (q5.run (q18.run (q28.run (q35.run (q43.run i)))))).stock⟩) (fun i => Housing.Stock.mul (q2 (q5.run (q18.run (q28.run (q35.run (q43.run i)))))).stock (q19
          (q28.run (q35.run (q43.run i)))) (q36 (q43.run i))) q48 q51 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q53 :); have q86 := (fun (q55 : Reidx q43.stage)
          (q56 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).stock (Housing.Stock.mul (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).stock (q19 (q28.run
          (q35.run (q43.run (q55.run i))))) (q36 (q43.run (q55.run i))))) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i)))))))
          (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q28) q35) q43) q55) :); have q58 := (Rep.reidx (@Rep.reidx _ _ _ u _
          (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q19 q20 q28) q35) q43) q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q28.run (q35.run (q43.run
          (q55.run i))))))).dial.toEnv) (@Transfer.Prog.models_empty q55.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ q57) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q57 :);
          have q61 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).dial.toEnv⟩)
          (fun i => (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).stock) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q25 _ u _ (fun i => q19 (q28.run (q35.run (q43.run
          (q55.run i))))) q61 q58 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.1.2) q25 _ v _ (fun i => q36 (q43.run (q55.run i))) q62 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q36 q37 q43) q55) :);
          have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Housing.Stencil.Mul._proof_1 q10 q15 u v) _ q63 :); have q65 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Production) (fun ρ => Housing.Stock.Scalar ρ.2.stock)
          (Scalar z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q52 (fun i => ⟨PUnit.unit, q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))⟩) (fun i => Housing.Stock.mul (q2 (q5.run
          (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).stock (q19 (q28.run (q35.run (q43.run (q55.run i))))) (q36 (q43.run (q55.run i)))) q57 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
          (@slot._proof_1 _ qi1 q52) _ q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))) (@Transfer.Prog.models_empty q55.stage)
          (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q28) q35) q43) q55) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q69 :);
          have q71 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))
          (@Transfer.Prog.models_empty q55.stage) q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q57 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _ q67.val _
          (fun i => Scenery.Stereo (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))) q71 q72 :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z)) _ q67.val _ (fun i => Scenery.Stereo (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2
          (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))) q73 q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) (FQ.Input.shapes (input z)) _ q67.val _ (fun i => Scenery.Stereo (q2 (q5.run (q18.run
          (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))) q74 q72 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 _ qi1 u) _
          (@Transfer.Prog.models_push _ _ _ _ _ u _ _ q57 q58) :); have q78 := (@Transfer.Prog.models_push q55.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ =>
          Shape.Hom ρ.1.2 ρ.2) q77 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (FQ.Input.shapes (input z)) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z)) (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z))
          (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (input z).f) q67.val) q67.val) q67.val) (slot z u) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q18.run (q28.run (q35.run (q43.run
          (q55.run i)))))))⟩, Scenery.Stereo (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))⟩, Scenery.Stereo (q2 (q5.run
          (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))⟩, Scenery.Stereo (q2 (q5.run (q18.run (q28.run (q35.run (q43.run
          (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery)
          (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i)))))))) (q19 (q28.run (q35.run (q43.run (q55.run i)))))) q75 q76 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 _ qi1 v) _
          (@Transfer.Prog.models_push _ _ _ _ _ v _ _ q57 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q36 q37 q43) q55)) :); have q80 := (@Transfer.Prog.models_push q55.stage
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q77 (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q77 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
          Shape ρ.1.1.2.g) (FQ.Input.shapes (input z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z)) (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ =>
          Shape ρ.2.g) (FQ.Input.shapes (input z)) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (input z).f) q67.val) q67.val) q67.val) (slot z u)) (slot z v) (fun i =>
          ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i)))))))⟩, Scenery.Stereo (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2 (q5.run
          (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))⟩, Scenery.Stereo (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run
          (q55.run i))))))))⟩, Scenery.Stereo (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))⟩, Stage.slotMul (Scenery.stage
          (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery) (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i)))))))) (q19 (q28.run (q35.run (q43.run (q55.run i)))))⟩) (fun i =>
          Stage.slotMul (Scenery.stage (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))).toScenery) (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i)))))))) (q36 (q43.run
          (q55.run i)))) q78 q79 :); have q81 := (Transfer.tr_eq _ (fun (i : ShelfModel.Sample) => Shape.Hom (g := (Production.frame (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i)))))))).g) (Scenery.Stereo (q2 (q5.run (q18.run
          (q28.run (q35.run (q43.run (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i))))))))) (Scenery.Stereo (q2 (q5.run (q18.run (q28.run (q35.run (q43.run
          (q55.run i))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q28.run (q35.run (q43.run (q55.run i)))))))))) (slot z q52) (Knobs.Arr.comp (slot z u) (slot z v)) _ _ q66 (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q80) :);
          have q84 := (fun (q82 : ShelfModel.Sample) => q0 _ (q29 (q35.run (q43.run (q55.run q82)))) (q44 (q55.run q82)) (q56 q82) :); (Transfer.doneBase q55.stage _ (Transfer.finish _ _ q81 q84) :) :);
          (Transfer.dischargeProof _ _ _ h _ q54 q86 :) :); (Transfer.dischargeProof _ _ _ hv _ q42 q87 :) :); (Transfer.discharge _ _ (Scalar z) _ _ q34 q88 :) :); (Transfer.dischargeProof _ _ _ hu _ q27 q89 :) :); (Transfer.discharge _ _
          (Scalar z) _ _ q17 q90 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q93 :)
        exact Transfer.doneClose _ _ q95); clear u v hu hv h; intro P u hu v hv h); exact P.stage.slotMul_mul _ hu hv h
  rw [z.button_eq m h,z.button_eq m hu,z.button_eq m hv,e]
  exact byMap_comp (z.hall m) (z.hall m) (z.hall m) (z.slot v) (z.slot u)

theorem button_add {u v} (hu : z.Admits u) (hv : z.Admits v)
    (h : z.Admits (z.plus u v)) :
    z.button m (z.plus u v) = z.button m u + z.button m v := by
  have e : z.slot (z.plus u v) = z.slot u + z.slot v := by
    (suffices q0 : ∀ (P : Production), ∀ {x10 : Housing.Stock.Scalar P.stock}, ∀ {x11 : Housing.Stock.Scalar P.stock}, @Eq (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
       (Production.shard P))) (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) (x10 + x11)) (@HAdd.hAdd (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery
       (Production.shard P))) (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) (@Shape.Hom ((Production.frame P).g) (Scenery.Stereo P.toScenery
       (Production.shard P)) (Scenery.Stereo P.toScenery (Production.shard P))) _ (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) x10) (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) x11)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
        let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10
        have q26 := Housing.Stencil.Plus._proof_1 (env z) (stock z) u v
        let q27 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 (stock z))
        have q35 := FQ.Input.instAddElMap._proof_1 (input z) (padWire z) (padWire z) (slot z u) (slot z v)
        let q43 := FQ.Input.Map (input z) (padWire z) (padWire z)
        have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q54 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
          (env._proof_1 z) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run i)).dial.toEnv) (@Transfer.Prog.models_empty q4.stage) q7 :);
          have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q6 :); have q12 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 (stock z) (fun i => ⟨PUnit.unit, (q2
          (q4.run i)).dial.toEnv⟩) (fun i => (q2 (q4.run i)).stock) q8 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q12 :); have q53 := (fun (q14 : Reidx q4.stage)
          (q15 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q4.run (q14.run i))).stock) (q16 : Rep q14.stage u q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2
          (q4.run (q14.run i))).dial.toEnv) (@Transfer.Prog.models_empty q14.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q14.stage)
          (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q14))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
          (Rep.reidx q3 q4) q14) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q18 :); have q20 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10
          (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q14.run i))).dial.toEnv⟩) (fun i => (q2 (q4.run (q14.run i))).stock) q17 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q20 :);
          have q52 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q4.run (q14.run (q22.run i)))).stock) (q24 : Rep q22.stage v q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run (q14.run (q22.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ q25) :);
          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q25 :); have q30 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 (stock z) (fun i =>
          ⟨PUnit.unit, (q2 (q4.run (q14.run (q22.run i)))).dial.toEnv⟩) (fun i => (q2 (q4.run (q14.run (q22.run i)))).stock) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q27 _ u _ (fun i => q15
          (q22.run i)) q30 (Rep.reidx q16 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.1.2) q27 _ v _ q23 q31 q24 :); have q33 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Production)
          (fun ρ => Housing.Stock.Scalar ρ.2.stock) (Scalar z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (plus z u v) (fun i => ⟨PUnit.unit, q2 (q4.run (q14.run (q22.run i)))⟩) (fun i =>
          q15 (q22.run i) + q23 i) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q32) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 _ qi1 (plus z u v)) _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q22) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 z.p) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q4.run (q14.run (q22.run i)))))
          (@Transfer.Prog.models_empty q22.stage) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q25 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _
          ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q4.run (q14.run (q22.run i)))).toScenery (Production.shard (q2 (q4.run (q14.run (q22.run i)))))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
          (FQ.Input.shapes (input z)) _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q4.run (q14.run (q22.run i)))).toScenery (Production.shard (q2 (q4.run (q14.run (q22.run i)))))) q40 q39 :);
          have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 _ qi1 u) _ (@Transfer.Prog.models_push _ _ _ _ _ u _ _ q25 (Rep.reidx q16 q22)) :); have q44 := (@Transfer.Prog.models_push q22.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q43 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z))
          (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (input z).f) (padWire z).val)
          (padWire z).val) (slot z u) (fun i => ⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q14.run (q22.run i))))⟩, Scenery.Stereo (q2 (q4.run (q14.run (q22.run i)))).toScenery (Production.shard (q2 (q4.run (q14.run
          (q22.run i)))))⟩, Scenery.Stereo (q2 (q4.run (q14.run (q22.run i)))).toScenery (Production.shard (q2 (q4.run (q14.run (q22.run i)))))⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q4.run (q14.run (q22.run i)))).toScenery)
          (Production.shard (q2 (q4.run (q14.run (q22.run i))))) (q15 (q22.run i))) q41 q42 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 _ qi1 v) _ (@Transfer.Prog.models_push _ _ _ _ _ v _ q23 q25 q24) :);
          have q46 := (@Transfer.Prog.models_push q22.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q43 (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q43 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes (input z))
          (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (input z).f) (padWire z).val)
          (padWire z).val) (slot z u)) (slot z v) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q14.run (q22.run i))))⟩, Scenery.Stereo (q2 (q4.run (q14.run (q22.run i)))).toScenery (Production.shard (q2 (q4.run (q14.run
          (q22.run i)))))⟩, Scenery.Stereo (q2 (q4.run (q14.run (q22.run i)))).toScenery (Production.shard (q2 (q4.run (q14.run (q22.run i)))))⟩, Stage.slotMul (Scenery.stage (q2 (q4.run (q14.run (q22.run i)))).toScenery) (Production.shard
          (q2 (q4.run (q14.run (q22.run i))))) (q15 (q22.run i))⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q4.run (q14.run (q22.run i)))).toScenery) (Production.shard (q2 (q4.run (q14.run (q22.run i))))) (q23 i)) q44 q45 :);
          have q47 := (Transfer.tr_eq _ (fun (i : ShelfModel.Sample) => Shape.Hom (g := (Production.frame (q2 (q4.run (q14.run (q22.run i))))).g) (Scenery.Stereo (q2 (q4.run (q14.run (q22.run i)))).toScenery (Production.shard (q2 (q4.run
          (q14.run (q22.run i)))))) (Scenery.Stereo (q2 (q4.run (q14.run (q22.run i)))).toScenery (Production.shard (q2 (q4.run (q14.run (q22.run i))))))) (slot z (plus z u v)) _ _ _ q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q46) :);
          have q50 := (fun (q48 : ShelfModel.Sample) => @q0 (q2 (q4.run (q14.run (q22.run q48)))) (q15 (q22.run q48)) (q23 q48) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _
          (Scalar z) _ _ q21 q52 :) :); (Transfer.discharge _ _ (Scalar z) _ _ q13 q53 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q54 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q56 :)
        exact Transfer.doneClose _ _ q58); clear u v hu hv h; intro P u v); exact P.stage.slotMul_add ..
  rw [z.button_eq m h,z.button_eq m hu,z.button_eq m hv,e]
  exact byMap_add (z.hall m) (z.hall m) (z.slot u) (z.slot v)

/-- Lane action on hall. -/
abbrev channel (a : z.Lane) : z.hall m ⟶ₕ z.hall m :=
  (z.hall m).byMap _ (z.lane a)

theorem button_lane (u a) :
    (z.channel m a).comp (z.button m u) = (z.button m u).comp (z.channel m a) := by
  by_cases hu : z.Admits u
  · have e : (z.slot u).comp (z.lane a) = (z.lane a).comp (z.slot u) := by
      (suffices q0 : ∀ (P : Production) (u : Housing.Stock.Scalar P.stock) (a : (Scenery.stage P.toScenery).D → (Scenery.stage P.toScenery).D → ℤ), Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) u ∘ₗ Stage.laneMul
         (Scenery.stage P.toScenery) (Production.shard P) a = Stage.laneMul (Scenery.stage P.toScenery) (Production.shard P) a ∘ₗ Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) u from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1
          let q18 := input z
          let q19 := padWire z
          let q20 := slot z u
          let q21 := lane z a
          let q31 := FQ.Input.Map q18 q19 q19
          have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q45 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
            have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
            (env._proof_1 z) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run i)).dial.toEnv) (@Transfer.Prog.models_empty q4.stage) q7 :);
            have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q6 :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.readType
            ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z))) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env)
            (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run i)).dial.toEnv⟩) (fun i => (q2 (q4.run i)).stock) q8 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Housing.Stock.Scalar ρ.2) _ _ q10 :); have q44 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q4.run (q12.run i))).stock) (q14 : Rep q12.stage u q13) => have q42 := (fun
            (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → (Scenery.stage (q2 (q4.run (q12.run (q15.run i)))).toScenery).D → (Scenery.stage (q2 (q4.run (q12.run (q15.run i)))).toScenery).D → ℤ) (q17 : Rep q15.stage a q16) =>
            have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q15) :);
            have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q18.f _ (fun i => Production.frame (q2 (q4.run (q12.run
            (q15.run i))))) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q15.run i))))
            (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q15) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.2.g) (FQ.Input.shapes q18) _ q19.val _ (fun i => Scenery.Stereo (q2 (q4.run (q12.run (q15.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q15.run i)))))) q24 q26 :); have q28 := (Transfer.Prog.models_push _
            (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes q18) _ q19.val _ (fun i => Scenery.Stereo (q2 (q4.run (q12.run (q15.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q15.run i)))))) q27 q26 :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) (FQ.Input.shapes q18) _ q19.val _ (fun i => Scenery.Stereo (q2 (q4.run (q12.run (q15.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run
            (q15.run i)))))) q28 q26 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 _ qi1 u) _ (@Transfer.Prog.models_push _ _ _ _ _ u _ _ q25 (@Rep.reidx _ _ _ u q13 q14 q15)) :);
            have q32 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q31 (Transfer.Prog.push
            ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (FQ.Input.shapes q18) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g)
            (FQ.Input.shapes q18) (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) (FQ.Input.shapes q18) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame)
            (fixed FQ.Frame) Transfer.Prog.empty q18.f) q19.val) q19.val) q19.val) q20 (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q12.run (q15.run i))))⟩, Scenery.Stereo (q2 (q4.run (q12.run (q15.run i)))).toScenery
            (Production.shard (q2 (q4.run (q12.run (q15.run i)))))⟩, Scenery.Stereo (q2 (q4.run (q12.run (q15.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q15.run i)))))⟩, Scenery.Stereo (q2 (q4.run (q12.run
            (q15.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q15.run i)))))⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q4.run (q12.run (q15.run i)))).toScenery) (Production.shard (q2 (q4.run (q12.run (q15.run i))))) (q13
            (q15.run i))) q29 q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@lane._proof_1 _ qi1 a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q16 q25 q17) :); have q34 := (@Transfer.Prog.models_push q15.stage
            ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q31 (Transfer.Prog.push
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q31 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
            (fun ρ => Shape ρ.1.1.2.g) (FQ.Input.shapes q18) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (FQ.Input.shapes q18) (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ =>
            Shape ρ.2.g) (FQ.Input.shapes q18) (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q18.f) q19.val) q19.val) q19.val) q20) q21 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run
            (q12.run (q15.run i))))⟩, Scenery.Stereo (q2 (q4.run (q12.run (q15.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q15.run i)))))⟩, Scenery.Stereo (q2 (q4.run (q12.run (q15.run i)))).toScenery (Production.shard (q2
            (q4.run (q12.run (q15.run i)))))⟩, Scenery.Stereo (q2 (q4.run (q12.run (q15.run i)))).toScenery (Production.shard (q2 (q4.run (q12.run (q15.run i)))))⟩, Stage.slotMul (Scenery.stage (q2 (q4.run (q12.run (q15.run i)))).toScenery)
            (Production.shard (q2 (q4.run (q12.run (q15.run i))))) (q13 (q15.run i))⟩) (fun i => Stage.laneMul (Scenery.stage (q2 (q4.run (q12.run (q15.run i)))).toScenery) (Production.shard (q2 (q4.run (q12.run (q15.run i)))))
            (q16 i)) q32 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@FQ.Input.knobs._proof_3 q18 q19 q19 q19 q20 q21) _ q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@FQ.Input.knobs._proof_3 q18 q19 q19 q19 q21 q20) _
            (@Transfer.Prog.models_push _ _ _ q31 _ q20 _ _ (@Transfer.Prog.models_push _ _ _ q31 _ q21 _ _ q29 q33) q30) :); have q37 := (Transfer.tr_eq _ _ (Knobs.Arr.comp q20 q21) (Knobs.Arr.comp q21 q20) _ _ q35 q36 :); have q40 := (fun
            (q38 : ShelfModel.Sample) => q0 (q2 (q4.run (q12.run (q15.run q38)))) (q13 (q15.run q38)) (q16 q38) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q37 q40) :) :); (Transfer.discharge _ _ (Lane z) _ _
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q12))) q42 :) :); (Transfer.discharge _ _
            (Scalar z) _ _ q11 q44 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q47 :)
          exact Transfer.doneClose _ _ q49); clear u a hu; intro P u a); exact P.stage.slot_lane_comm ..
    rw [z.button_eq m hu, channel, ← byMap_comp, ← byMap_comp, e]
  · ext; simp [z.button_invalid m hu]

end OAI.NumberTheory.EllipticRank.Casting.Performance
