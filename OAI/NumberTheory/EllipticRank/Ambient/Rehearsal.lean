-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Choreography
public import OAI.NumberTheory.EllipticRank.Ambient.Provisions
public import OAI.NumberTheory.EllipticRank.Ambient.Booking
public import OAI.NumberTheory.EllipticRank.Ambient.Delivered

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq

set_option synthInstance.maxSize 4096

variable [Spectrum.WAPI]

theorem playhouse_veto (z : Playhouse) (h : Provisions z.p) :
    Geo.Veto (Ej 20) (z.showing .high).env (z.showing .high).stock := by
  refine @veto_match _ _ _ _ _ (@h.premises.veto) ?_ ?_
  · (suffices q0 : ∀ (P : Production), P.dial.toEnv = P.dial.toEnv from (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Scenery) (q8 : Rep q6 (sceneOf z.p) q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ q7
          (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Housing.Env) _ q9 (@Transfer.tr_std q6 Type Housing.Env) :); (Transfer.doneBase q6 _ q10 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Scenery) q11 :)
        have q18 := Performance.env._proof_1 (Playhouse.showing z View.high)
        have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q24 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
          (sceneOf._proof_1 z.p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q15 :);
          have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((Playhouse.showing z View.high).p) _ (fun i => q2
          (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q20 := (Transfer.tr_eq _ _ _ (Performance.env (Playhouse.showing z View.high)) _ _ q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q19) :); have q22 := (fun
          (q21 : ShelfModel.Sample) => q0 (q2 (q4.run q21)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q24 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q26 :)
        exact Transfer.doneClose _ _ q28); intro P); rfl
  · (suffices q0 : ∀ (P : Production), P.stock ≍ P.stock from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := sceneOf z.p
        let q11 := fixed Housing.Env
        have q15 := fun (q6 : ShelfModel.Stage) => have q13 := (fun (q7 : ShelfModel.Sample → Scenery) (q8 : Rep q6 q9 q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q9 _ q7
          (@Transfer.Prog.models_empty q6) q8 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) _ q11 _ q10 (@Transfer.tr_std q6 Type Housing.Env) :); (Transfer.doneBase q6 _ q12 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Scenery) q13 :)
        let q20 := Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q9
        have q21 := Transfer.doneClose _ _ q15
        let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Housing.Env) (fun ρ => ρ.2.dial.toEnv) q20 q11 q21
        let q28 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) q11 Transfer.Prog.empty q22)
        have q32 := fun (q24 : ShelfModel.Stage) => have q30 := (fun (q25 : ShelfModel.Sample → Scenery) (q26 : Rep q24 q9 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q9 _ q25
          (@Transfer.Prog.models_empty q24) q26 :); have q29 := (Transfer.Prog.fits _ (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _ q28 _ q27 (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24
          (PUnit.{1}) _ q11 _ q22 _ _ (@Transfer.Prog.models_empty q24) (@Transfer.Prog.rep_read q24 _ _ _ q20 q11 q21 _ q27))) :); (Transfer.doneBase q24 _ q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Scenery) q30 :)
        have q34 := Transfer.doneClose _ _ q32
        let q36 := Playhouse.showing z View.high
        have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q46 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
          (sceneOf._proof_1 z.p) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q9 _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q17 :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q11 _ q22 _ (fun i => (q2 (q4.run i)).dial.toEnv)
          (@Transfer.Prog.models_empty q4.stage) q19 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q18 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock ρ.2.d) q28 _ (Transfer.Prog.read
          ((_ : PUnit.{1}) × Scenery) (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) q20 q28 q34) _ (fun i => (q2 (q4.run i)).stock) q23 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ q36.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Performance.env._proof_1 q36) _ q37 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q11 _ (Performance.env q36) _ (fun i => (q2 (q4.run i)).dial.toEnv) q35 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
          (Performance.stock._proof_1 q36) _ q37 :); have q41 := (@Transfer.Prog.models_push q4.stage ((_ : (ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.readType
          ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) q11 Transfer.Prog.empty (Performance.env q36))) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Env) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q28 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Housing.Env) q11 Transfer.Prog.empty q22) (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Housing.Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) q20 q28 q34)) (Performance.env q36)) (Performance.stock q36) (fun i =>
          ⟨⟨⟨PUnit.unit, (q2 (q4.run i)).dial.toEnv⟩, (q2 (q4.run i)).stock⟩, (q2 (q4.run i)).dial.toEnv⟩) (fun i => (q2 (q4.run i)).stock) q39 q40 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≍ ρ.2) _ _ q41 :);
          have q44 := (fun (q43 : ShelfModel.Sample) => q0 (q2 (q4.run q43)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q42 q44) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q46 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q48 :)
        exact Transfer.doneClose _ _ q50); intro P); rfl

/-- Station construction under program condition `P`. -/
def Virtuosity (P : Hy Program → Prop) : Prop :=
  ∀ z : Playhouse, Provisions z.p → P (pamphlet z.p) →
    ∃ b : Showpiece z, b.Ready ∧ (∃ t, b.Signed t) ∧ Gauges (b.plates .mid .big)

theorem premiere (geo : Geo.Goal) (gate : Gate.Audience) (host : Hospitality)
    (fees : ∃ K0, 10^12 ≤ K0 ∧ Uniform K0)
    (ready : Oracle.Ready) (mill : FQ.Delivery)
    {P : Hy Program → Prop} (plan : Choreography P) (skill : Virtuosity P) :
    Delivered := by
  obtain ⟨K0,lo,uni⟩ := fees
  refine ⟨K0,lo,?_⟩
  intro a cost i
  obtain ⟨s,pre,h⟩ := premises geo host uni a cost i
  obtain ⟨q,rfl,bits,goods⟩ := plan s pre
  obtain ⟨p,e,ink⟩ : ∃ p, pamphlet p = q ∧ (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Production.Inked (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p)) := by
    have house := pre.privileges
    (suffices qqq0 : ∀ (q : Program), Scenery.Privileges q.toScenery → ∃ p, p.toProgram = q ∧ Production.Inked p from (by
        rename_i qqi1
        set_option backward.isDefEq.respectTransparency false in
        have qq6 := Choreography._proof_1 q
        have qq27 := fun (qq1 : ShelfModel.Stage) => have qq25 := (fun (qq2 : ShelfModel.Sample → Program) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_read _ _ _ _ _ (Choreography._proof_1 q) _ qq4 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (Transfer.Prog.read
          ((_ : PUnit.{1}) × Program) (fun ρ => Scenery) (fun ρ => ρ.2.toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed Scenery) qq6) _ (fun i => (qq2 i).toScenery)
          (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => Scenery.Privileges ρ.2) _ _ qq7 :); have qq24 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : ShelfModel.Sample), Scenery.Privileges (qq2
          (qq9.run i)).toScenery) => have qq19 := (fun (qq11 : Hy Production) (qq12 : Reidx qq9.stage) (qq13 : ShelfModel.Sample → Production) (qq14 : Rep qq12.stage qq11 qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ qq11 _ qq13 (@Transfer.Prog.models_empty qq12.stage) qq14 :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (pamphlet._proof_1 qq11) _ qq15 :); have qq17 := (Transfer.tr_eq _ _
          (pamphlet qq11) _ _ _ qq16 (Rep.reidx (Rep.reidx qq3 qq9) qq12) :); have qq18 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Inked ρ.2) _ _ qq15 :); (Transfer.tr_and _ _ _ _ qq17 qq18 :) :);
          have qq20 := (@Transfer.tr_ex qq9.stage (fixed Production) (fun i => Production) (fun p => pamphlet p = q ∧ Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Production.Inked ρ.2)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p)) (fun i p => p.toProgram = qq2 (qq9.run i) ∧ Production.Inked p) (@Transfer.tr_std qq9.stage (Type 2) Production) qq19 :);
          have qq22 := (fun (qq21 : ShelfModel.Sample) => qqq0 _ (qq10 qq21) :); (Transfer.doneBase qq9.stage _ (Transfer.finish _ _ qq20 qq22) :) :); (Transfer.dischargeProof _ _ _ house _ qq8 qq24 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq25 :)
        exact Transfer.doneClose _ _ qq27); clear q pre h bits goods house; intro q house)
    exact booking gate q house.house
  have scene : sceneOf p = (Transfer.Prog.read ((_ : PUnit.{1}) × Program) (fun ρ => Scenery) (fun ρ => (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed Scenery) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → Program) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ qq2
                                  (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => Scenery) (fun ρ => ρ.2.toScenery) _ (fixed Scenery) _ qq4 (@Transfer.tr_std qq1 (Type 2) Scenery) :);
                                  (Transfer.doneBase qq1 _ qq5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq6 :)
                                exact Transfer.doneClose _ _ qq8))) := by
    (suffices qqq0 : ∀ (p : Production) (q : Program), p.toProgram = q → p.toScenery = q.toScenery from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq19 := fun (qq12 : ShelfModel.Stage) => have qq17 := (fun (qq13 : ShelfModel.Sample → Program) (qq14 : Rep qq12 q qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ qq13
          (@Transfer.Prog.models_empty qq12) qq14 :); have qq16 := (Transfer.Prog.fits _ (fun ρ => Scenery) (fun ρ => ρ.2.toScenery) _ (fixed Scenery) _ qq15 (@Transfer.tr_std qq12 (Type 2) Scenery) :); (Transfer.doneBase qq12 _ qq16 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq12 (Type 2) Program) qq17 :)
        have qq31 := fun (qq1 : ShelfModel.Stage) => have qq29 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 p qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (pamphlet._proof_1 p) _ qq6 :); have qq27 := (fun (qq4 : ShelfModel.Sample → Program) (qq5 : Rep qq1 q qq4) => have qq25 := (fun
          (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), (qq2 (qq8.run i)).toProgram = qq4 (qq8.run i)) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ (fun i => qq2 (qq8.run i))
          (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 p) _ qq10 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _
          (fun i => qq4 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq5 qq8) :); have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq19) _ qq20 :); have qq23 := (fun (qq22 : ShelfModel.Sample) =>
          qqq0 _ _ (qq9 qq22) :); have qq24 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (sceneOf p) _ _ _ qq11 qq21) qq23 :); (Transfer.doneBase qq8.stage _ qq24 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _
          (pamphlet p) _ _ _ qq7 qq5) qq25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq29 :)
        exact Transfer.doneClose _ _ qq31); clear q pre h bits goods p e ink; intro p q e); subst q; rfl
  have supplies : Provisions p := by
    refine ⟨scene.symm ▸ pre, ?_, ink⟩
    rw [←runbits_succ]
    have : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).bits) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed ℕ) (by
               (set_option backward.isDefEq.respectTransparency false in
                have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 p qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ qq2
                  (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ qq4 (@Transfer.tr_std qq1 Type ℕ) :); (Transfer.doneBase qq1 _ qq5 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq6 :)
                exact Transfer.doneClose _ _ qq8))) = (Transfer.Prog.read ((_ : PUnit.{1}) × Program) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).bits) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed ℕ) (by
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → Program) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Program)
                                                             (fixed Program) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ qq4
                                                             (@Transfer.tr_std qq1 Type ℕ) :); (Transfer.doneBase qq1 _ qq5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq6 :)
                                                           exact Transfer.doneClose _ _ qq8))) := by 
                                       (suffices qqq0 : ∀ (p : Production) (q : Program), p.toProgram = q → p.bits = q.bits from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have qq17 := fun (qq10 : ShelfModel.Stage) => have qq15 := (fun (qq11 : ShelfModel.Sample → Production) (qq12 : Rep qq10 p qq11) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                             (fixed Production) _ p _ qq11 (@Transfer.Prog.models_empty qq10) qq12 :); have qq14 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ qq13 (@Transfer.tr_std qq10 Type ℕ) :);
                                             (Transfer.doneBase qq10 _ qq14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 (Type 2) Production) qq15 :)
                                           have qq27 := fun (qq20 : ShelfModel.Stage) => have qq25 := (fun (qq21 : ShelfModel.Sample → Program) (qq22 : Rep qq20 q qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => Program)
                                             (fixed Program) _ q _ qq21 (@Transfer.Prog.models_empty qq20) qq22 :); have qq24 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ qq23 (@Transfer.tr_std qq20 Type ℕ) :);
                                             (Transfer.doneBase qq20 _ qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq20 (Type 2) Program) qq25 :)
                                           have qq39 := fun (qq1 : ShelfModel.Stage) => have qq37 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 p qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                             (fixed Production) _ p _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (pamphlet._proof_1 p) _ qq6 :); have qq35 := (fun
                                             (qq4 : ShelfModel.Sample → Program) (qq5 : Rep qq1 q qq4) => have qq33 := (fun (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), (qq2 (qq8.run i)).toProgram = qq4 (qq8.run i)) =>
                                             have qq18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ (fun i => qq2 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :);
                                             have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq17) _ qq18 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ (fun i => qq4
                                             (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq5 qq8) :); have qq29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq27) _ qq28 :); have qq31 := (fun
                                             (qq30 : ShelfModel.Sample) => qqq0 _ _ (qq9 qq30) :); have qq32 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq19 qq29) qq31 :); (Transfer.doneBase qq8.stage _ qq32 :) :);
                                             (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ (pamphlet p) _ _ _ qq7 qq5) qq33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq35 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq37 :)
                                           exact Transfer.doneClose _ _ qq39); clear q pre h bits goods p e ink scene; intro p q e); subst q; rfl
    rw [this,bits]
  let z := supplies.playhouse ready mill
  obtain ⟨b,R,S,G⟩ := skill z supplies (show P (pamphlet p) by rwa [e])
  refine ⟨z,b,Soundstage.match_of_stage ?_,⟨R,S,playhouse_veto z supplies⟩,G⟩
  change snapshot (sceneOf p) = _
  rwa [scene]

end OAI.NumberTheory.EllipticRank.Casting
