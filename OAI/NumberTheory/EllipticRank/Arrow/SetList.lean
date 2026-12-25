-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Activate
public import OAI.NumberTheory.EllipticRank.Flux.Target

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable {z : Playhouse} (b : Showpiece z) (v : View)

open Flux ScaleSeq

/-- A request which sees all jams as good is set for Flux.
Use with `e := rfl` (eliminating transport). -/
theorem Premiere.setup {b : Showpiece z} (p : b.Premiere)
    (a : Request (z.fuel .high).toMill)
    (e : (b.plates .high .solo).V 1 = a.V)
    (h : ∀ j : Jam (b.plates .high .solo) (b.grid .high .solo),
      a.Good (e ▸ (j.first))) :
    Nonempty a.Setup := by
  cases a with
  | mk V =>
    change _ = V at e
    subst V
    obtain ⟨t,s⟩ := p.souvenirs
    exact ⟨{
      e := (z.showing .high).env
      S := (z.showing .high).stock
      tolInv := Ej 20
      veto := p.veto
      action := s.opener
      good_scalar := fun c _ => h (s.jam .high (.inl c))
      good_gate := fun g _ => h (s.jam .high (.inr g))
      activate := fun _ _ h => s.start (by (suffices q0 : ∀ (capture : Production) (capture_1 : ℝ)
                                              (x : Housing.Stock.Table capture.stock), Housing.Ready capture.dial.toEnv capture.stock capture_1⁻¹ x → Housing.Ready capture.dial.toEnv capture.stock capture_1⁻¹ x from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _
                                               let q6 := Ej 20
                                               let q7 := Playhouse.showing z View.high
                                               let q10 := env q7
                                               let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty q10
                                               let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q13
                                               let q15 := stock q7
                                               let q21 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                 Housing.Stock ρ.2.d) q14 q13 q15)
                                               have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                 (fixed Production) _ q7.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 q7) _ q8 :); have q11 := (Transfer.Prog.models_push _
                                                 (fun ρ => Housing.Env) (fixed Housing.Env) _ q10 _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (stock._proof_1 q7) _ q8 :); have q16 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩)
                                                 (fun i => (q2 i).stock) q11 q12 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q16 :); have q45 := (fun (q4 : ShelfModel.Sample → ℝ)
                                                 (q5 : Rep q1 q6 q4) => have q44 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q18.run i)).stock) (q20 : Rep q18.stage qi1 q19) =>
                                                 have q22 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ q10 _ (fun i => (q2 (q18.run i)).dial.toEnv) (@Transfer.Prog.models_empty q18.stage)
                                                 (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx q1 _ _ z.p q2 q3 q18))) :);
                                                 have q23 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q7.p _ (fun i => q2 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q3 q18) :);
                                                 have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 q7) _ q23 :); have q25 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                                 Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q18.run i)).dial.toEnv⟩) (fun i => (q2 (q18.run i)).stock) q22 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                 (fixed ℝ) _ q6 _ (fun i => q4 (q18.run i)) q25 (Rep.reidx q5 q18) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.2) q21 _ qi1 _ q19 q26 q20 :);
                                                 have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2⁻¹ ρ.2) _ _ q27 :); have q43 := (fun (q29 : Reidx q18.stage)
                                                 (q30 : ∀ (i : ShelfModel.Sample), Housing.Ready (q2 (q18.run (q29.run i))).dial.toEnv (q2 (q18.run (q29.run i))).stock (q4 (q18.run (q29.run i)))⁻¹ (q19 (q29.run i))) =>
                                                 have q31 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ q10 _ (fun i => (q2 (q18.run (q29.run i))).dial.toEnv) (@Transfer.Prog.models_empty q29.stage)
                                                 (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ z.p _
                                                 (Rep.reidx q3 q18) q29))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q7.p _ (fun i => q2 (q18.run (q29.run i)))
                                                 (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q3 q18) q29) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 q7) _ q32 :);
                                                 have q34 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q18.run (q29.run i))).dial.toEnv⟩)
                                                 (fun i => (q2 (q18.run (q29.run i))).stock) q31 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => q4 (q18.run (q29.run i)))
                                                 (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q5 q18) q29) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q6) _ q35 :);
                                                 have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q6⁻¹) _ (fun i => (q4 (q18.run (q29.run i)))⁻¹) q34 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Housing.Stock.Table ρ.1.2) q21 _ qi1 _ (fun i => q19 (q29.run i)) q37 (@Rep.reidx _ q21 _ qi1 q19 q20 q29) :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                 Housing.Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ _ _ (q30 q40) :); have q42 := (Transfer.finish
                                                 (Performance.Ready q7 q6⁻¹ qi1) _ q39 q41 :); (Transfer.doneBase q29.stage _ q42 :) :); (Transfer.dischargeProof _ _ _ h _ q28 q43 :) :); (Transfer.discharge _ _ _ _ _ q17 q44 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q47 :)
                                               exact Transfer.doneClose _ _ q49); rename_i qc1 qc0; clear qc1 qc0 h; intro capture capture _ h); exact h)
      double := double (b.plates .high .solo) (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := (plates b View.high Rack.solo).toParams
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Tropic.Step.one q4
                                                   have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                   let q8 := Params.d q2
                                                   have q11 := fun (q9 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q9)
                                                   have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                   have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q5) (@Iff.refl _) q14
                                                   have q16 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                   have q17 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v q8)
                                                   have q18 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                   have q20 := fun (q1 : ¬Params.Width q2 1) => have q13 := (fun (q7 : Tropic.Cmp q4 (Scale.v q8) q5 q5) => have q12 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod q8 1)
                                                     (Classical.byContradiction q11) q7 :); (q1 q12 :) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q13 q16 _ q17 q18 :); (Tropic.Mag.finish _ _ q19 :)
                                                   exact Classical.byContradiction q20))
    }⟩

end OAI.NumberTheory.EllipticRank.Casting.Showpiece
