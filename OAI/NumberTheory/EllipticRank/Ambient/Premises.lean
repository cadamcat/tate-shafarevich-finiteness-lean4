-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.NSA.Named
public import OAI.NumberTheory.EllipticRank.Ambient.Score
public import OAI.NumberTheory.EllipticRank.Ambient.Match
public import OAI.NumberTheory.EllipticRank.Ambient.Capacity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA
open Housing
open Pitch (bell)

variable [Spectrum.WAPI]

structure Scenery.Privileges (s : Scenery) : Prop where
  score : Score s.theater.P s.K0
  house : Nonempty s.theater.House

/-- Main premises for mask preparation. -/
structure Premises (s : Hy Scenery) : Prop where
  size : StageLimits (snapshot s)
  pitch : Pitch.On (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial) (fun ρ => (delta% ρ.2).dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed Gate.Dial) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q4 (@Transfer.tr_std q1 Type Gate.Dial) :); (Transfer.doneBase q1 _ q5 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
                        exact Transfer.doneClose _ _ q8)))
  pad : (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ) (by
            (set_option backward.isDefEq.respectTransparency false in
             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
             exact Transfer.doneClose _ _ q8))) = padCount
  privileges : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Scenery) (fun ρ => Scenery.Privileges (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s))
  veto : Geo.Veto bell (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Env) (fun ρ => (delta% ρ.2).dial.toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed Env) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Env) _ q4 (@Transfer.tr_std q1 Type Env) :); (Transfer.doneBase q1 _ q5 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
                            exact Transfer.doneClose _ _ q8))) (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Stock (delta% ρ.2).dial.d) (fun ρ => (delta% ρ.2).stock) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Env) (fun ρ => (delta% ρ.2).dial.toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed Env) (by
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Scenery) (fixed Scenery) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Env) _ q4
                                                                      (@Transfer.tr_std q1 Type Env) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
                                                                    exact Transfer.doneClose _ _ q8))))) (by
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Scenery) (q7 : Rep q5 s q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Scenery) (fixed Scenery) _ s _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Env) _ q8
                                                                      (@Transfer.tr_std q5 Type Env) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 2) Scenery) q10 :)
                                                                    let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s
                                                                    have q15 := Transfer.doneClose _ _ q12
                                                                    let q16 := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Env) (fun ρ => ρ.2.dial.toEnv) q14 (fixed Env) q15
                                                                    have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Scenery) (fixed Scenery) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q4 :);
                                                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ q16 _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q13 :);
                                                                      have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _
                                                                      (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty q16)) _ q4 q18 :);
                                                                      (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q20 :)
                                                                    exact Transfer.doneClose _ _ q22)))

set_option maxHeartbeats 4000000 in
/-- Obtaining all premises. -/
theorem premises (geo : Geo.Goal) (host : Hospitality) {K0 : ℝ} (uni : Uniform K0)
    (z : Soundstage) (cost : z.K0 = (std K0))
    (i : (Transfer.Prog.readProp ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => ∃ (u : (delta% ρ.2).K), u ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1)) (Transfer.Prog.push PUnit.{1} (fun
      (ρ : PUnit.{1}) => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toStageData.1)))) :
    ∃ s, Premises s ∧ snapshot s = z.toStageData := by
  obtain ⟨x,h⟩ := Pitch.start
  have can : Geo.Can bell (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Env) (fun ρ => (delta% ρ.2).toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Env) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.toEnv) _ (fixed Env) _ q4 (@Transfer.tr_std q1 Type Env) :); (Transfer.doneBase q1 _ q5 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                               exact Transfer.doneClose _ _ q8))) := by
    rw [h.env]
    exact geo _ (Geo.large_Ej _ (by decide))
  obtain ⟨S,fits,veto⟩ := can
  suffices ∃ s : Hy Scenery, (snapshot s).like z.toStageData ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial) (fun ρ => (delta% ρ.2).dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
    (fixed Scenery) Transfer.Prog.empty s) (fixed Gate.Dial) (by
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Scenery) (fixed Scenery) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _
                                                                      (fixed Gate.Dial) _ q4 (@Transfer.tr_std q1 Type Gate.Dial) :); (Transfer.doneBase q1 _ q5 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
                                                                    exact Transfer.doneClose _ _ q8))) = x ∧
      (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
           exact Transfer.doneClose _ _ q8))) = padCount ∧ (Transfer.Prog.readProp ((_ : PUnit.{1}) × Scenery) (fun ρ => Scenery.Privileges (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s)) ∧ 
                                              (Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Gate.Dial) × Stock (delta% ρ.2).d) × Scenery) (fun ρ => (delta% (delta% ρ.1).2) ≍ (delta% ρ.2).stock) (Transfer.Prog.push
                                                ((ρ : (_ : PUnit.{1}) × Gate.Dial) × Stock (delta% ρ.2).d) (fun ρ => Scenery) (fixed Scenery) (Transfer.Prog.push ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Stock (delta% ρ.2).d)
                                                (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (Transfer.Prog.read
                                                ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Env) (fun ρ => (delta% ρ.2).toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Env) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
                                                     (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.toEnv) _ (fixed Env) _ q4
                                                     (@Transfer.tr_std q1 Type Env) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                                                   exact Transfer.doneClose _ _ q8))))) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) S) s)) by
    obtain ⟨s,e,d,p,g,f⟩ := this
    have e' := StageData.match_of_like e
    refine ⟨s,⟨by rw [e']; exact z.size, d.symm ▸ h, p, g, ?_⟩,e'⟩
    have d' : (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Env) (fun ρ => (delta% ρ.2).toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Env) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.toEnv) _ (fixed Env) _ q4 (@Transfer.tr_std q1 Type Env) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                   exact Transfer.doneClose _ _ q8))) = (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Env) (fun ρ => (delta% ρ.2).dial.toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed Env) (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
                                                               (fixed Scenery) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Env) _ q4
                                                               (@Transfer.tr_std q1 Type Env) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
                                                             exact Transfer.doneClose _ _ q8))) := by
      (suffices q0 : ∀ (s : Scenery) (x : Gate.Dial), s.dial = x → x.toEnv = s.dial.toEnv from (by
          set_option backward.isDefEq.respectTransparency false in
          have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Scenery) (q8 : Rep q6 s q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q7
            (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ (fixed Gate.Dial) _ q9 (@Transfer.tr_std q6 Type Gate.Dial) :); (Transfer.doneBase q6 _ q10 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Scenery) q11 :)
          have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → Gate.Dial) (q20 : Rep q18 x q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q19
            (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.toEnv) _ (fixed Env) _ q21 (@Transfer.tr_std q18 Type Env) :); (Transfer.doneBase q18 _ q22 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Gate.Dial) q23 :)
          have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Scenery) (q30 : Rep q28 s q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q29
            (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.dial.toEnv) _ (fixed Env) _ q31 (@Transfer.tr_std q28 Type Env) :); (Transfer.doneBase q28 _ q32 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Scenery) q33 :)
          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q43 := (fun (q4 : ShelfModel.Sample → Gate.Dial) (q5 : Rep q1 x q4) => have q41 := (fun
            (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), (q2 (q16.run i)).dial = q4 (q16.run i)) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ (fun i => q4 (q16.run i))
            (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q5 q16) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q26 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
            (fixed Scenery) _ s _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q36 :); have q39 := (fun
            (q38 : ShelfModel.Sample) => q0 _ _ (q17 q38) :); have q40 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q27 q37) q39 :); (Transfer.doneBase q16.stage _ q40 :) :); (Transfer.dischargeProof _ _ _ d _
            (Transfer.tr_eq _ _ _ _ _ _ q15 q5) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q45 :)
          exact Transfer.doneClose _ _ q47); clear x h S fits veto s e d p g f e'; intro s x d); rw [d]
    refine @veto_match _ _ _ _ _ (@veto) d' ?_
    (suffices q0 : ∀ (x : Gate.Dial) (S : Stock x.d) (s : Scenery), S ≍ s.stock → S ≍ s.stock from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := fixed Env
        have q12 := fun (q4 : ShelfModel.Stage) => have q10 := (fun (q5 : ShelfModel.Sample → Gate.Dial) (q6 : Rep q4 x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q5
          (@Transfer.Prog.models_empty q4) q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.toEnv) _ q8 _ q7 (@Transfer.tr_std q4 Type Env) :); (Transfer.doneBase q4 _ q9 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Gate.Dial) q10 :)
        have q15 := Transfer.doneClose _ _ q12
        let q16 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Env) (fun ρ => ρ.2.toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) q8 q15
        let q24 := fixed Scenery
        have q40 := fun (q33 : ShelfModel.Stage) => have q38 := (fun (q34 : ShelfModel.Sample → Scenery) (q35 : Rep q33 s q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q24 _ s _ q34
          (@Transfer.Prog.models_empty q33) q35 :); have q37 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.dial.toEnv) _ q8 _ q36 (@Transfer.tr_std q33 Type Env) :); (Transfer.doneBase q33 _ q37 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 2) Scenery) q38 :)
        let q43 := Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) q24 Transfer.Prog.empty s
        have q44 := Transfer.doneClose _ _ q40
        let q45 := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Env) (fun ρ => ρ.2.dial.toEnv) q43 q8 q44
        let q51 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) q8 Transfer.Prog.empty q45)
        have q55 := fun (q47 : ShelfModel.Stage) => have q53 := (fun (q48 : ShelfModel.Sample → Scenery) (q49 : Rep q47 s q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q24 _ s _ q48
          (@Transfer.Prog.models_empty q47) q49 :); have q52 := (Transfer.Prog.fits _ (fun ρ => Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) _ q51 _ q50 (@Transfer.Prog.rep_readType q47 _ _ _ _ (@Transfer.Prog.models_push q47
          (PUnit.{1}) _ q8 _ q45 _ _ (@Transfer.Prog.models_empty q47) (@Transfer.Prog.rep_read q47 _ _ _ q43 q8 q44 _ q50))) :); (Transfer.doneBase q47 _ q52 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 2) Scenery) q53 :)
        have q57 := Transfer.doneClose _ _ q55
        have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Env) q8 _ q16 _ (fun i => (q2 i).toEnv)
          (@Transfer.Prog.models_empty q1) q14 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q17 :); have q66 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → Stock (q2 (q19.run i)).d)
          (q21 : Rep q19.stage S q20) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ (fun i => q2 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q3 q19) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) q8 Transfer.Prog.empty q16)) _ S _ q20 q25 q21 :);
          have q64 := (fun (q22 : ShelfModel.Sample → Scenery) (q23 : Rep q19.stage s q22) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q24 _ s _ q22 q26 q23 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≍ ρ.2.stock) _ _ q27 :); have q63 := (fun (q29 : Reidx q19.stage) (q30 : ∀ (i : ShelfModel.Sample), q20 (q29.run i) ≍ (q22 (q29.run i)).stock) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Env) q8 _ q16 _ (fun i =>
          (q2 (q19.run (q29.run i))).toEnv) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q8 q15 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ x _ _ (@Transfer.Prog.models_empty q29.stage)
          (@Rep.reidx _ _ _ x _ (Rep.reidx q3 q19) q29))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Env) q8 Transfer.Prog.empty q16)) _ S _ (fun i => q20 (q29.run i)) q31 (@Rep.reidx _ _ _ S q20 q21 q29) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q24 _ s _ (fun i => q22 (q29.run i))
          (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q23 q29) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Env) q8 _ q45 _ (fun i => (q22
          (q29.run i)).dial.toEnv) q32 q42 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q41 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q51 _ (Transfer.Prog.read
          ((_ : PUnit.{1}) × Scenery) (fun ρ => Stock ρ.2.dial.d) (fun ρ => ρ.2.stock) q43 q51 q57) _ (fun i => (q22 (q29.run i)).stock) q46 q56 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≍ ρ.2) _ _ q58 :);
          have q61 := (fun (q60 : ShelfModel.Sample) => q0 _ _ _ (q30 q60) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q59 q61) :) :); (Transfer.dischargeProof _ _ _ f _ q28 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q19.stage (Type 2) Scenery) q64 :) :); (Transfer.discharge _ _ _ _ _ q18 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q67 :)
        exact Transfer.doneClose _ _ q69); clear x h S fits veto s e d p g f e' d'; intro x S s f)
    exact f
  have nz := pad_large
  have lane := z.lane_fit h
  unfold Soundstage.padCard at lane
  have pad := Soundstage.pad_fit h
  have prime := z.prime_fit h
  have depth := z.depth_fit h
  have mem := z.size.q_mem
  have fin := z.fin
  have ne := z.nonempty
  have n : (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
               (set_option backward.isDefEq.respectTransparency false in
                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                exact Transfer.doneClose _ _ q8))) = z.n := h.n.trans z.size.n.symm
  simp only [StageData.like,snapshot]
  (suffices q0 : ∀ (k : StationField), ∀ (kit : @Kit k.K _ (NF.kits._proof_1
     ⟨PUnit.unit, k⟩)), ∀ (padCount : ℕ), ∀ (L : Type), ∀ (primes : Finset Nat.Primes), ∀ (q : Nat.Primes), ∀ (bar : ℝ), ∀ (x30 : Gate.Dial), ∀ (x31 : Stock x30.d), (Housing.Fits x30.toEnv x31) → (∃ (u : k.K), u ^ OfNat.ofNat
     (nat_lit 2) = -OfNat.ofNat (nat_lit 1)) → ∀ (capture : ℝ), (capture = K0) → (@Not (@Eq ℕ padCount (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) → (Nat.cast (Nat.card
     (Fin padCount × L × Arch k.K)) ≤ x30.s⁻¹) → (padCount ≤ x30.I.G) → (Finset.card primes ≤ x30.I.l) → (OfNat.ofNat (nat_lit 0) ≤ bar ∧ Nat.cast
     (nat_lit 2) * bar ≤ x30.I.B) → (q ∈ primes) → (Finite L) → (Nonempty L) → ∀ (x44 : ℕ), (x30.n = x44) → @Exists Scenery (fun (s : Scenery) => @And (@And (s.toStationField = k) (@And (@HEq (@Kit s.K _ (StageData.like._proof_3
     ⟨⟨⟨⟨PUnit.unit, s.toStationField⟩, s.kit⟩, k⟩, kit⟩)) s.kit (@Kit k.K _ (StageData.like._proof_4 ⟨⟨⟨⟨PUnit.unit, s.toStationField⟩, s.kit⟩, k⟩, kit⟩)) kit)
     (s.K0 = capture ∧ s.dial.n = x44 ∧ s.bar = bar ∧ s.L = L ∧ s.primes = primes ∧ s.q = q))) (s.dial = x30 ∧ s.pad = padCount ∧ Scenery.Privileges s ∧ x31 ≍ s.stock)) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed StationField
      let q5 := z.toStageData
      let q23 := q5.primes
      let q32 := fixed ℝ
      let q33 := q5.bar
      let q38 := fixed Gate.Dial
      have q46 := fun (q39 : ShelfModel.Stage) => have q44 := (fun (q40 : ShelfModel.Sample → Gate.Dial) (q41 : Rep q39 x q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ q40
        (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.fits _ (fun ρ => Env) (fun ρ => ρ.2.toEnv) _ (fixed Env) _ q42 (@Transfer.tr_std q39 Type Env) :); (Transfer.doneBase q39 _ q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Gate.Dial) q44 :)
      let q49 := Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) q38 Transfer.Prog.empty x
      have q50 := Transfer.doneClose _ _ q46
      let q51 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Env) (fun ρ => ρ.2.toEnv) q49 (fixed Env) q50
      let q57 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty q51)
      have q89 := Soundstage.padCard._proof_1 z
      have q98 := fun (q91 : ShelfModel.Stage) => have q96 := (fun (q92 : ShelfModel.Sample → Gate.Dial) (q93 : Rep q91 x q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ q92
        (@Transfer.Prog.models_empty q91) q93 :); have q95 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s) _ q32 _ q94 (@Transfer.tr_std q91 Type ℝ) :); (Transfer.doneBase q91 _ q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 Type Gate.Dial) q96 :)
      have q99 := Transfer.doneClose _ _ q98
      let q100 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℝ) (fun ρ => ρ.2.s) q49 q32 q99
      have q116 := fun (q109 : ShelfModel.Stage) => have q114 := (fun (q110 : ShelfModel.Sample → Gate.Dial) (q111 : Rep q109 x q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ q110
        (@Transfer.Prog.models_empty q109) q111 :); have q113 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.I.G) _ (fixed ℕ) _ q112 (@Transfer.tr_std q109 Type ℕ) :); (Transfer.doneBase q109 _ q113 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 Type Gate.Dial) q114 :)
      have q118 := Transfer.doneClose _ _ q116
      have q138 := fun (q131 : ShelfModel.Stage) => have q136 := (fun (q132 : ShelfModel.Sample → Gate.Dial) (q133 : Rep q131 x q132) => have q134 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ q132
        (@Transfer.Prog.models_empty q131) q133 :); have q135 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.I.l) _ (fixed ℕ) _ q134 (@Transfer.tr_std q131 Type ℕ) :); (Transfer.doneBase q131 _ q135 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q131 Type Gate.Dial) q136 :)
      have q140 := Transfer.doneClose _ _ q138
      have q151 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q161 := fun (q154 : ShelfModel.Stage) => have q159 := (fun (q155 : ShelfModel.Sample → Gate.Dial) (q156 : Rep q154 x q155) => have q157 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ q155
        (@Transfer.Prog.models_empty q154) q156 :); have q158 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.I.B) _ q32 _ q157 (@Transfer.tr_std q154 Type ℝ) :); (Transfer.doneBase q154 _ q158 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q154 Type Gate.Dial) q159 :)
      have q164 := Transfer.doneClose _ _ q161
      have q194 := fun (q187 : ShelfModel.Stage) => have q192 := (fun (q188 : ShelfModel.Sample → Gate.Dial) (q189 : Rep q187 x q188) => have q190 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ q188
        (@Transfer.Prog.models_empty q187) q189 :); have q191 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q190 (@Transfer.tr_std q187 Type ℕ) :); (Transfer.doneBase q187 _ q191 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q187 Type Gate.Dial) q192 :)
      have q348 := fun (q1 : ShelfModel.Stage) => have q346 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5.k q2) => have q344 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q342 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage q5.kit q9) => have q340 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q338 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage (ScaleSeq.EjN 14) q13) => have q336 := (fun (q15 : Reidx q11.stage) (q16 : ∀ (i : ShelfModel.Sample), q13 (q15.run i) = q13 (q15.run i)) =>
        have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q15 :); have q334 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q15.stage q5.L q17) => have q332 := (fun (q19 : Reidx q15.stage)
        (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q330 := (fun (q21 : ShelfModel.Sample → Finset Nat.Primes) (q22 : Rep q19.stage q23 q21) => have q328 := (fun (q24 : Reidx q19.stage)
        (q25 : ∀ (i : ShelfModel.Sample), q21 (q24.run i) = q21 (q24.run i)) => have q76 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q15) q19) q24 :); have q219 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q9 q10 q11) q15) q19) q24 :); have q326 := (fun (q26 : ShelfModel.Sample → Nat.Primes) (q27 : Rep q24.stage q5.q q26) => have q324 := (fun (q28 : Reidx q24.stage) (q29 : ∀ (i : ShelfModel.Sample), q26
        (q28.run i) = q26 (q28.run i)) => have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q64 q19) q24) q28 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q19) q24) q28 :); have q322 := (fun (q30 : ShelfModel.Sample → ℝ)
        (q31 : Rep q28.stage q33 q30) => have q320 := (fun (q34 : Reidx q28.stage) (q35 : ∀ (i : ShelfModel.Sample), q30 (q34.run i) = q30 (q34.run i)) => have q125 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q24) q28) q34 :); have q318 := (fun
        (q36 : ShelfModel.Sample → Gate.Dial) (q37 : Rep q34.stage x q36) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ q36 (@Transfer.Prog.models_empty q34.stage) q37 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q47 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ q51 _ (fun i => (q36 i).toEnv)
        (@Transfer.Prog.models_empty q34.stage) q48 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Stock ρ.2.d) _ _ q52 :); have q317 := (fun (q54 : Reidx q34.stage) (q55 : (i : ShelfModel.Sample) → Stock (q36 (q54.run i)).d)
        (q56 : Rep q54.stage S q55) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ (fun i => q36 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q37 q54) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ q51 _ (fun i => (q36 (q54.run i)).toEnv) (@Transfer.Prog.models_empty q54.stage) (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q58) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Stock ρ.2.d) q57 _ S _ q55 q59 q56 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Fits ρ.1.2 ρ.2) _ _ q60 :); have q77 := (Rep.reidx (Rep.reidx
        (Rep.reidx q76 q28) q34) q54 :); have q169 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q28) q34) q54 :); have q220 := (Rep.reidx (Rep.reidx (Rep.reidx q219 q28) q34) q54 :); have q316 := (fun (q62 : Reidx q54.stage)
        (q63 : ∀ (i : ShelfModel.Sample), Housing.Fits (q36 (q54.run (q62.run i))).toEnv (q55 (q62.run i))) => have q66 := (Rep.reidx (Rep.reidx (Rep.reidx q65 q34) q54) q62 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5.k _ (fun i => q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run i))))))))))) (@Transfer.Prog.models_empty q62.stage) q66 :); have q68 := (Transfer.Prog.tr_readProp _
        (fun (ρ : (_ : PUnit.{1}) × StationField) => ∃ (u : ρ.2.K), u ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1) :) _ _ q67 :); have q83 := (Rep.reidx (Rep.reidx (Rep.reidx q82 q34) q54) q62 :); have q146 := (Rep.reidx (Rep.reidx
        (Rep.reidx q31 q34) q54) q62 :); have q315 := (fun (q69 : Reidx q62.stage) (q70 : (∀ (i : ShelfModel.Sample), ∃ (u : (q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run
        (q69.run i)))))))))))).K), u ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1) :)) => have q101 := (Rep.reidx (Rep.reidx (Rep.reidx q37 q54) q62) q69 :); have q126 := (Rep.reidx (Rep.reidx (Rep.reidx q125 q54) q62) q69 :);
        have q313 := (fun (q71 : ShelfModel.Sample → ℝ) (q72 : Rep q69.stage q5.K0 q71) => have q73 := (Transfer.tr_eq _ _ _ _ _ _ q72 (@Transfer.tr_std q69.stage ℝ K0) :); have q312 := (fun (q74 : Reidx q69.stage)
        (q75 : ∀ (i : ShelfModel.Sample), q71 (q74.run i) = K0) => have q78 := (Rep.reidx (Rep.reidx (Rep.reidx q77 q62) q69) q74 :); have q79 := (Transfer.tr_eq _ _ _ _ _ _ q78 (@Transfer.tr_std q74.stage ℕ 0) :); have q170 := (Rep.reidx
        (Rep.reidx (Rep.reidx q169 q62) q69) q74 :); have q221 := (Rep.reidx (Rep.reidx (Rep.reidx q220 q62) q69) q74 :); have q310 := (fun (q80 : Reidx q74.stage) (q81 : ∀ (i : ShelfModel.Sample), ¬q13 (q15.run (q19.run (q24.run (q28.run
        (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run i)))))))))) = 0) => have q84 := (Rep.reidx (Rep.reidx (Rep.reidx q83 q69) q74) q80 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ScaleSeq.EjN 14) _
        (fun i => q13 (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run i))))))))))) (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ _ _ _ _ q78 q80) :); have q86 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q5.L _ (fun i => q17 (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run i)))))))))) q85 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ q5.k _ (fun i => q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run i)))))))))))))) q86 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q66 q69) q74) q80) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Soundstage.padCard._proof_1 z) _ q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (Transfer.Prog.read
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × StationField) (fun ρ => ℝ) (fun ρ => Nat.cast (Nat.card (Fin ρ.1.1.2 × ρ.1.2 × Arch ρ.2.K))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => StationField) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (ScaleSeq.EjN 14)) q5.L) q5.k) q32 q89) _ (fun i => Nat.cast (Nat.card (Fin
        (q13 (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run i))))))))))) × q17 (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run i))))))))) × Arch (q2 (q6.run (q8.run
        (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run i)))))))))))))).K))) (@Transfer.Prog.models_empty q80.stage) q88 :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        Gate.Dial) q38 _ x _ (fun i => q36 (q54.run (q62.run (q69.run (q74.run (q80.run i)))))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q101 q74) q80) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q32 _ q100 _ (fun i => (q36 (q54.run (q62.run (q69.run (q74.run (q80.run i)))))).s) (@Transfer.Prog.models_empty q80.stage) (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q102) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instInvHy._proof_1 ℝ Real.instInv q100) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (q100⁻¹) _ (fun i => (q36 (q54.run (q62.run (q69.run (q74.run (q80.run i)))))).s⁻¹) q90 q104 :);
        have q106 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q105 :); have q147 := (Rep.reidx (Rep.reidx (Rep.reidx q146 q69) q74) q80 :); have q272 := (Rep.reidx (@Rep.reidx _ q57 _ S _ (@Rep.reidx _ q57 _ S _
        (@Rep.reidx _ q57 _ S q55 q56 q62) q69) q74) q80 :); have q309 := (fun (q107 : Reidx q80.stage) (q108 : ∀ (i : ShelfModel.Sample), Nat.cast (Nat.card (Fin (q13 (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run
        (q74.run (q80.run (q107.run i)))))))))))) × q17 (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run i)))))))))) × Arch (q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run
        (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run i))))))))))))))).K)) ≤ (q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run i))))))).s⁻¹) => have q117 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q116) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q38 _ x _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q38 _ x _ (Rep.reidx (Rep.reidx q101 q74) q80) q107)) :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ padCount _ (fun i => q13 (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run i))))))))))))
        (@Transfer.Prog.models_empty q107.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q78 q80) q107) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ =>
        ℕ) (fun ρ => ρ.2.I.G) q49 (fixed ℕ) q118) _ (fun i => (q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run i))))))).I.G) q119 q117 :); have q121 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q120 :);
        have q127 := (Rep.reidx (Rep.reidx (Rep.reidx q126 q74) q80) q107 :); have q207 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q66 q69) q74) q80) q107 :); have q228 := (Rep.reidx (Rep.reidx
        (Rep.reidx q72 q74) q80) q107 :); have q308 := (fun (q122 : Reidx q107.stage) (q123 : ∀ (i : ShelfModel.Sample), q13 (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run
        (q122.run i)))))))))))) ≤ (q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run i)))))))).I.G) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes)
        (@Transfer.Prog.models_empty q122.stage) (@Transfer.tr_std q122.stage Type Nat.Primes) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q23 _ (fun i => q21 (q24.run (q28.run (q34.run (q54.run
        (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run i))))))))))) q124 (Rep.reidx q127 q122) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 hPrimes q23) _ q128 :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q23) _ (fun i => Finset.card (q21 (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run i))))))))))))
        (@Transfer.Prog.models_empty q122.stage) q129 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q138) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q38 _ x _ _ (@Transfer.Prog.models_empty q122.stage)
        (@Rep.reidx _ q38 _ x _ (@Rep.reidx _ q38 _ x _ (Rep.reidx (Rep.reidx q101 q74) q80) q107) q122)) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ)
        (fun ρ => ρ.2.I.l) q49 (fixed ℕ) q140) _ (fun i => (q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run i)))))))).I.l) q130 q139 :); have q142 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q141 :);
        have q171 := (Rep.reidx (Rep.reidx (Rep.reidx q170 q80) q107) q122 :); have q222 := (Rep.reidx (Rep.reidx (Rep.reidx q221 q80) q107) q122 :); have q307 := (fun (q143 : Reidx q122.stage) (q144 : ∀ (i : ShelfModel.Sample), Finset.card
        (q21 (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run i)))))))))))) ≤ (q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run i))))))))).I.l) =>
        have q145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q143.stage) (@Transfer.tr_std q143.stage ℝ 0) :); have q148 := (Rep.reidx (Rep.reidx (Rep.reidx q147 q107) q122) q143 :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q33 _ (fun i => q30 (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run i)))))))))) q145 q148 :); have q150 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q149 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q33) _ (@Transfer.Prog.models_push _ _ _ q32 _ q33 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q32 _ _ _ _
        (@Transfer.Prog.models_empty q143.stage) (@Transfer.tr_std _ ℝ _)) q148) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (2 * q33) _ (fun i => Nat.cast 2 * q30 (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run
        (q107.run (q122.run (q143.run i)))))))))) (@Transfer.Prog.models_empty q143.stage) q152 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ (fun i => q36 (q54.run (q62.run (q69.run (q74.run (q80.run
        (q107.run (q122.run (q143.run i))))))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ q38 _ x _ (@Rep.reidx _ q38 _ x _ (@Rep.reidx _ q38 _ x _ (Rep.reidx (Rep.reidx q101 q74) q80) q107) q122) q143) :);
        have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q161) _ q162 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℝ) (fun ρ =>
        ρ.2.I.B) q49 q32 q164) _ (fun i => (q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run i))))))))).I.B) q153 q163 :); have q166 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q165 :);
        have q268 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q78 q80) q107) q122) q143 :); have q273 := (Rep.reidx (Rep.reidx (Rep.reidx q272 q107) q122) q143 :); have q305 := (fun
        (q167 : Reidx q143.stage) (q168 : ∀ (i : ShelfModel.Sample), 0 ≤ q30 (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run i)))))))))) ∧ Nat.cast 2 * q30 (q34.run (q54.run (q62.run (q69.run
        (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run i)))))))))) ≤ (q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run i)))))))))).I.B) => have q172 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q167.stage) (@Transfer.tr_std q167.stage Type Nat.Primes) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset hPrimes) _ q23 _ (fun i => q21 (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run i))))))))))))) q172 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q127 q122) q143) q167) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ q5.q _ (fun i => q26 (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run
        (q167.run i)))))))))))) q173 (Rep.reidx (Rep.reidx q171 q143) q167) :); have q175 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q174 :); have q178 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q84 q107) q122) q143) q167 :); have q195 := (Rep.reidx (@Rep.reidx _ q38 _ x _ (@Rep.reidx _ q38 _ x _ (@Rep.reidx _ q38 _ x _ (Rep.reidx (Rep.reidx q101 q74) q80) q107) q122) q143) q167 :);
        have q208 := (Rep.reidx (Rep.reidx (Rep.reidx q207 q122) q143) q167 :); have q229 := (Rep.reidx (Rep.reidx (Rep.reidx q228 q122) q143) q167 :); have q304 := (fun (q176 : Reidx q167.stage) (q177 : ∀ (i : ShelfModel.Sample), q26
        (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run i)))))))))))) ∈ q21 (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run
        (q143.run (q167.run (q176.run i)))))))))))))) => have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5.L _ (fun i => q17 (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run
        (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run i))))))))))))))) (@Transfer.Prog.models_empty q176.stage) (Rep.reidx q178 q176) :); have q180 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q179 :);
        have q223 := (Rep.reidx (Rep.reidx (Rep.reidx q222 q143) q167) q176 :); have q302 := (fun (q181 : Reidx q176.stage) (q182 : ∀ (i : ShelfModel.Sample), Finite (q17 (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run
        (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run i))))))))))))))))) => have q240 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q127 q122) q143) q167) q176) q181 :); have q269 := (Rep.reidx (Rep.reidx (Rep.reidx q268 q167) q176) q181 :); have q274 := (Rep.reidx (Rep.reidx (Rep.reidx q273 q167) q176) q181 :); have q300 := (fun
        (q183 : Reidx q181.stage) (q184 : ∀ (i : ShelfModel.Sample), Nonempty (q17 (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run
        (q183.run i)))))))))))))))))) => have q196 := (Rep.reidx (Rep.reidx (Rep.reidx q195 q176) q181) q183 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ (fun i => q36 (q54.run (q62.run (q69.run (q74.run
        (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run i))))))))))))) (@Transfer.Prog.models_empty q183.stage) q196 :); have q198 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q194) _ q197 :);
        have q209 := (Rep.reidx (Rep.reidx (Rep.reidx q208 q176) q181) q183 :); have q230 := (Rep.reidx (Rep.reidx (Rep.reidx q229 q176) q181) q183 :); have q235 := (Rep.reidx (@Rep.reidx _ q32 _ _ _ (@Rep.reidx _ q32 _ _ _
        (@Rep.reidx _ q32 _ _ _ q148 q167) q176) q181) q183 :); have q298 := (fun (q185 : ShelfModel.Sample → ℕ) (q186 : Rep q183.stage q5.n q185) => have q296 := (fun (q199 : Reidx q183.stage) (q200 : ∀ (i : ShelfModel.Sample), (q36
        (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i)))))))))))))).n = q185 (q199.run i)) => have q224 := (Rep.reidx (Rep.reidx
        (Rep.reidx q223 q181) q183) q199 :); have q243 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q171 q143) q167) q176) q181) q183) q199 :);
        have q282 : (∀ (q201 : Hy Scenery), ∀ (q202 : Reidx q199.stage), ∀ (q203 : ShelfModel.Sample → Scenery), (Rep q202.stage q201 q203) → @Transfer.Tr q202.stage ((Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField)
          (fun ρ => ρ.2.toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) q4 (snapshot._proof_1 q201) = q5.k ∧ Transfer.Prog.readProp
          ((ρ : (_ : (ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) × StationField) × Kit ρ.snd.K) (fun ρ => ρ.fst.fst.snd ≍ ρ.snd) (Transfer.Prog.push ((_ : (ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) × StationField) (fun ρ =>
          Kit ρ.snd.K) (NF.kits q5.k) (Transfer.Prog.push ((ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) (fun ρ => StationField) q4 (Transfer.Prog.push ((_ : Unit) × StationField) (fun ρ => Kit ρ.snd.K) (NF.kits (Transfer.Prog.read
          ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.2.toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) q4 (snapshot._proof_1 q201))) (Transfer.Prog.push Unit
          (fun ρ => StationField) q4 Transfer.Prog.empty (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.snd.toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
          (fixed Scenery) Transfer.Prog.empty q201) q4 (snapshot._proof_1 q201))) (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Kit ρ.snd.K) (fun ρ => ρ.snd.kit) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
          (fixed Scenery) Transfer.Prog.empty q201) (NF.kits (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.2.toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
          (fixed Scenery) Transfer.Prog.empty q201) q4 (snapshot._proof_1 q201))) (snapshot._proof_3 q201))) q5.k) q5.kit) ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℝ) (fun ρ => ρ.2.K0)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) q32 (snapshot._proof_4 q201) = q5.K0 ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => ρ.2.dial.n)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) (fixed ℕ) (snapshot._proof_5 q201) = q5.n ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℝ) (fun ρ => ρ.2.bar)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) q32 (snapshot._proof_6 q201) = q33 ∧ Transfer.Prog.readType ((_ : Unit) × Scenery) (fun ρ => ρ.snd.L) (Transfer.Prog.push Unit (fun ρ =>
          Scenery) (fixed Scenery) Transfer.Prog.empty q201) = q5.L ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Finset Nat.Primes) (fun ρ => ρ.2.primes) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
          (fixed Scenery) Transfer.Prog.empty q201) (HFinset hPrimes) (snapshot._proof_7 q201) = q23 ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Nat.Primes) (fun ρ => ρ.2.q) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
          (fixed Scenery) Transfer.Prog.empty q201) hPrimes (snapshot._proof_8 q201) = q5.q) ∧ Transfer.Prog.read ((_ : Unit) × Scenery) (fun ρ => Gate.Dial) (fun ρ => ρ.snd.dial) (Transfer.Prog.push Unit (fun ρ => Scenery)
          (fixed Scenery) Transfer.Prog.empty q201) q38 (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (std Scenery) q201) (Transfer.Prog.Fits ((_ : Unit) × Scenery) (fun ρ => Gate.Dial) (fun ρ => ρ.snd.dial)
          (Transfer.Prog.push Unit (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) q38) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial) (fun ρ =>
          ρ.2.dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) q38) (fixed Scenery) q201 Scenery (Transfer.tr_std (Type 2) Scenery) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
          ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) q38) (Transfer.Prog.fits ((_ : PUnit.{1}) × Scenery) (fun ρ =>
          Gate.Dial) (fun ρ => ρ.2.dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) q38 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Scenery)
          (fixed Scenery) Transfer.Prog.empty q201 (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Gate.Dial))) = x ∧ Transfer.Prog.read ((_ : Unit) × Scenery) (fun ρ => ℕ) (fun ρ => ρ.snd.pad)
          (Transfer.Prog.push Unit (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (std Scenery) q201) (Transfer.Prog.Fits ((_ : Unit) × Scenery) (fun ρ =>
          ℕ) (fun ρ => ρ.snd.pad) (Transfer.Prog.push Unit (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Scenery)
          (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) (fixed ℕ)) (fixed Scenery) q201 Scenery (Transfer.tr_std (Type 2) Scenery) fun y h => Transfer.doneBase j
          (Transfer.Prog.Fits ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) (fixed ℕ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Scenery)
          (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Scenery)
          (fixed Scenery) Transfer.Prog.empty q201 (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = ScaleSeq.EjN 14 ∧ Transfer.Prog.readProp ((_ : Unit) × Scenery) (fun ρ => Scenery.Privileges ρ.snd)
          (Transfer.Prog.push Unit (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201) ∧ Transfer.Prog.readProp ((_ : (ρ : (_ : Unit) × Gate.Dial) × Stock ρ.snd.d) × Scenery) (fun ρ => ρ.fst.snd ≍ ρ.snd.stock) (Transfer.Prog.push
          ((ρ : (_ : Unit) × Gate.Dial) × Stock ρ.snd.d) (fun ρ => Scenery) (fixed Scenery) (Transfer.Prog.push ((_ : Unit) × Gate.Dial) (fun ρ => Stock ρ.snd.d) q57 (Transfer.Prog.push Unit (fun ρ =>
          Gate.Dial) q38 Transfer.Prog.empty x) S) q201)) (fun (x206 : ShelfModel.Sample) => @And (@And (@Eq StationField (@Scenery.toStationField ((@Sigma.mk Unit (fun (ρ : Unit) => Scenery) Unit.unit (q203 x206)).2)) (q2 (q6.run (q8.run
          (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206)))))))))))))))))))))))) (@And (@HEq
          (@Kit (@StationField.K (@Sigma.snd Unit (fun ρ => StationField) (@Sigma.fst ((_ : Unit) × StationField) (fun ρ => Kit ρ.snd.K) (@Sigma.fst ((ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) (fun ρ => StationField) (@Sigma.fst
          ((_ : (ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) × StationField) (fun ρ => Kit ρ.snd.K) (⟨⟨⟨⟨(), (q203 x206).toStationField⟩, (q203 x206).kit⟩, q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run
          (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))))⟩, q9 (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run
          (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))⟩)))))) _ _) (@Sigma.snd ((_ : Unit) × StationField) (fun ρ => Kit ρ.snd.K) (@Sigma.fst
          ((ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) (fun ρ => StationField) (@Sigma.fst ((_ : (ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) × StationField) (fun ρ => Kit ρ.snd.K)
          (⟨⟨⟨⟨(), (q203 x206).toStationField⟩, (q203 x206).kit⟩, q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run
          (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))))⟩, q9 (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run
          (q183.run (q199.run (q202.run x206))))))))))))))))))))⟩)))) (@Kit (@StationField.K (@Sigma.snd ((ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) (fun ρ => StationField) (@Sigma.fst
          ((_ : (ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) × StationField) (fun ρ => Kit ρ.snd.K) (⟨⟨⟨⟨(), (q203 x206).toStationField⟩, (q203 x206).kit⟩, q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run
          (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))))⟩, q9 (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run
          (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))⟩)))) _ _) (@Sigma.snd
          ((_ : (ρ : (_ : Unit) × StationField) × Kit ρ.snd.K) × StationField) (fun ρ => Kit ρ.snd.K) (⟨⟨⟨⟨(), (q203 x206).toStationField⟩, (q203 x206).kit⟩, q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run
          (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))))⟩, q9 (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run
          (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))⟩))) (@And (@Eq ℝ (@Scenery.K0 ((@Sigma.mk Unit (fun (ρ : Unit) => Scenery) Unit.unit
          (q203 x206)).2)) (q71 (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))) (@And (@Eq ℕ (@Gate.Dial.n (@Scenery.dial ((@Sigma.mk Unit (fun (ρ : Unit) =>
          Scenery) Unit.unit (q203 x206)).2))) (q185 (q199.run (q202.run x206)))) (@And (@Eq ℝ (@Scenery.bar ((@Sigma.mk Unit (fun (ρ : Unit) => Scenery) Unit.unit (q203 x206)).2)) (q30 (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run
          (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))) (@And (@Eq Type (@Scenery.L (@Sigma.snd Unit (fun ρ => Scenery) (⟨(), q203 x206⟩))) (q17 (q19.run (q24.run (q28.run
          (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206)))))))))))))))))))) (@And (@Eq (Finset Nat.Primes) (@Scenery.primes
          ((@Sigma.mk Unit (fun (ρ : Unit) => Scenery) Unit.unit (q203 x206)).2)) (q21 (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run
          (q202.run x206))))))))))))))))))) (@Eq Nat.Primes (@Scenery.q ((@Sigma.mk Unit (fun (ρ : Unit) => Scenery) Unit.unit (q203 x206)).2)) (q26 (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run
          (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))))))) (@And (@Eq Gate.Dial (@Scenery.dial (@Sigma.snd Unit (fun ρ => Scenery) (⟨(), q203 x206⟩))) (q36 (q54.run (q62.run (q69.run
          (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206)))))))))))))))) (@And (@Eq ℕ (@Scenery.pad (@Sigma.snd Unit (fun ρ => Scenery) (⟨(), q203 x206⟩))) (q13 (q15.run
          (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))))))))) (@And (@Scenery.Privileges _
          (@Sigma.snd Unit (fun ρ => Scenery) (⟨(), q203 x206⟩))) (@HEq (@Stock (@Env.d (@Gate.Dial.toEnv (@Sigma.snd Unit (fun ρ => Gate.Dial) (@Sigma.fst ((_ : Unit) × Gate.Dial) (fun ρ => Stock ρ.snd.d) (@Sigma.fst
          ((ρ : (_ : Unit) × Gate.Dial) × Stock ρ.snd.d) (fun ρ => Scenery) (⟨⟨⟨(), q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run
          (q202.run x206))))))))))))))⟩, q55 (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206)))))))))))))⟩, q203 x206⟩))))))) (@Sigma.snd
          ((_ : Unit) × Gate.Dial) (fun ρ => Stock ρ.snd.d) (@Sigma.fst ((ρ : (_ : Unit) × Gate.Dial) × Stock ρ.snd.d) (fun ρ => Scenery) (⟨⟨⟨(), q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run
          (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))⟩, q55 (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run
          (q202.run x206)))))))))))))⟩, q203 x206⟩))) (@Stock (@Env.d (@Gate.Dial.toEnv (@Scenery.dial (@Sigma.snd ((ρ : (_ : Unit) × Gate.Dial) × Stock ρ.snd.d) (fun ρ => Scenery) (⟨⟨⟨(), q36 (q54.run (q62.run (q69.run (q74.run (q80.run
          (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))⟩, q55 (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run
          (q202.run x206)))))))))))))⟩, q203 x206⟩)))))) (@Scenery.stock (@Sigma.snd ((ρ : (_ : Unit) × Gate.Dial) × Stock ρ.snd.d) (fun ρ => Scenery) (⟨⟨⟨(), q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run
          (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run x206))))))))))))))⟩, q55 (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run
          (q202.run x206)))))))))))))⟩, q203 x206⟩))))))))) := (fun (q201 : Hy Scenery) (q202 : Reidx q199.stage) (q203 : ShelfModel.Sample → Scenery) (q204 : Rep q202.stage q201 q203) => have q205 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery) (fixed Scenery) _ q201 _ q203 (@Transfer.Prog.models_empty q202.stage) q204 :); have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q201) _ q205 :); have q210 := (Transfer.tr_eq _ _ _ _ _ _ q206 (Rep.reidx
        (Rep.reidx q209 q199) q202) :); have q211 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_3 q201) _ q205 :); let q212 := (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty q201 :);
        have q213 := (snapshot._proof_1 q201 :); let q214 := (NF.kits (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.2.toStationField) q212 q4 q213) :); have q215 := (snapshot._proof_3 q201 :);
        have q216 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.2.toStationField) q212 q4 q213) _ (fun i => (q203 i).toStationField)
        (@Transfer.Prog.models_empty q202.stage) q206 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) q214 _ (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Kit ρ.2.K) (fun ρ => ρ.2.kit) q212 q214 q215) _
        (fun i => (q203 i).kit) q216 q211 :); have q218 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5.k _ (fun i => q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run
        (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run i))))))))))))))))))))))) q217 (Rep.reidx (Rep.reidx q209 q199) q202) :); have q225 := (Transfer.Prog.models_push _ (fun ρ =>
        Kit ρ.2.K) (NF.kits q5.k) _ q5.kit _ (fun i => q9 (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run
        (q202.run i))))))))))))))))))))) q218 (Rep.reidx q224 q202) :); have q226 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≍ ρ.2) _ _ q225 :); have q227 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_4 q201) _ q205 :);
        have q231 := (Transfer.tr_eq _ _ _ _ _ _ q227 (Rep.reidx (Rep.reidx q230 q199) q202) :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q201) _ q205 :); have q233 := (Transfer.tr_eq _ _ _ _ _ _ q232 (Rep.reidx
        (Rep.reidx q186 q199) q202) :); have q234 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q201) _ q205 :); have q236 := (Transfer.tr_eq _ _ _ _ _ _ q234 (Rep.reidx (Rep.reidx q235 q199) q202) :);
        have q237 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q205 :); have q238 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q178 q176) q181) q183) q199) q202 :);
        have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q201) _ q205 :); have q241 := (Rep.reidx (Rep.reidx (Rep.reidx q240 q183) q199) q202 :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_8 q201) _ q205 :); have q244 := (Transfer.tr_eq _ _ _ _ _ _ q242 (Rep.reidx q243 q202) :); have q245 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ q239 q241) q244 :); have q246 := (Transfer.tr_and _ _ _ _
        (Transfer.tr_eq _ _ _ _ _ _ q237 q238) q245 :); have q247 := (Transfer.tr_and _ _ _ _ q233 (Transfer.tr_and _ _ _ _ q236 q246) :); have q248 := (Transfer.tr_and _ _ _ _ q226 (Transfer.tr_and _ _ _ _ q231 q247) :); have q256 := (fun
        (q249 : ShelfModel.Stage) => have q254 := (fun (q250 : ShelfModel.Sample → Scenery) (q251 : Rep q249 q201 q250) => have q252 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q201 _ q250
        (@Transfer.Prog.models_empty q249) q251 :); have q253 := (Transfer.Prog.fits _ (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) _ q38 _ q252 (@Transfer.tr_std q249 Type Gate.Dial) :); (Transfer.doneBase q249 _ q253 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q249 (Type 2) Scenery) q254 :) :); have q257 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q256) _ q205 :); have q258 := (Transfer.tr_eq _ _ _ _ _ _ q257
        (@Rep.reidx _ q38 _ x _ (@Rep.reidx _ q38 _ x _ q196 q199) q202) :); have q266 := (fun (q259 : ShelfModel.Stage) => have q264 := (fun (q260 : ShelfModel.Sample → Scenery) (q261 : Rep q259 q201 q260) =>
        have q262 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q201 _ q260 (@Transfer.Prog.models_empty q259) q261 :); have q263 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.pad) _ (fixed ℕ) _ q262
        (@Transfer.tr_std q259 Type ℕ) :); (Transfer.doneBase q259 _ q263 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q259 (Type 2) Scenery) q264 :) :); have q267 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q266) _ q205 :); have q270 := (Rep.reidx (Rep.reidx (Rep.reidx q269 q183) q199) q202 :); have q271 := (Transfer.Prog.tr_readProp _ (fun ρ => Scenery.Privileges ρ.2) _ _ q205 :); have q275 := (Rep.reidx
        (Rep.reidx (Rep.reidx q274 q183) q199) q202 :); have q276 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) q38 _ x _ (fun i => q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run
        (q181.run (q183.run (q199.run (q202.run i))))))))))))))) (@Transfer.Prog.models_empty q202.stage) (@Rep.reidx _ q38 _ x _ (@Rep.reidx _ q38 _ x _ q196 q199) q202) :); have q277 := (Transfer.Prog.models_push _ (fun ρ =>
        Stock ρ.2.d) q57 _ S _ (fun i => q55 (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run (q202.run i)))))))))))))) q276 q275 :);
        have q278 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q201 _ q203 q277 q204 :); have q279 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≍ ρ.2.stock) _ _ q278 :); have q280 := (Transfer.tr_and _ _ _ _
        (Transfer.tr_eq _ _ _ _ _ _ q267 q270) (Transfer.tr_and _ _ _ _ q271 q279) :); (Transfer.tr_and _ _ _ _ (Transfer.tr_and _ _ _ _ q210 q248) (Transfer.tr_and _ _ _ _ q258 q280) :) :); have q283 := (@Transfer.tr_ex q199.stage
        (fixed Scenery) (fun i => Scenery) (fun s => (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.2.toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
        (fixed Scenery) Transfer.Prog.empty s) q4 (snapshot._proof_1 s) = q5.k ∧ Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × StationField) × Kit ρ.2.K) × StationField) × Kit ρ.2.K) (fun ρ => ρ.1.1.2 ≍ ρ.2) (Transfer.Prog.push
        ((_ : (ρ : (_ : PUnit.{1}) × StationField) × Kit ρ.2.K) × StationField) (fun ρ => Kit ρ.2.K) (NF.kits q5.k) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × Kit ρ.2.K) (fun ρ => StationField) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Kit ρ.2.K) (NF.kits (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.2.toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
        (fixed Scenery) Transfer.Prog.empty s) q4 (snapshot._proof_1 s))) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ =>
        ρ.2.toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) q4 (snapshot._proof_1 s))) (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Kit ρ.2.K) (fun ρ => ρ.2.kit)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (NF.kits (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.2.toStationField)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) q4 (snapshot._proof_1 s))) (snapshot._proof_3 s))) q5.k) q5.kit) ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℝ) (fun ρ => ρ.2.K0)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) q32 (snapshot._proof_4 s) = q5.K0 ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => ρ.2.dial.n)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ) (snapshot._proof_5 s) = q5.n ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℝ) (fun ρ => ρ.2.bar)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) q32 (snapshot._proof_6 s) = q33 ∧ Transfer.Prog.readType ((_ : PUnit.{1}) × Scenery) (fun ρ => ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Scenery) (fixed Scenery) Transfer.Prog.empty s) = q5.L ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Finset Nat.Primes) (fun ρ => ρ.2.primes) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
        (fixed Scenery) Transfer.Prog.empty s) (HFinset hPrimes) (snapshot._proof_7 s) = q23 ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Nat.Primes) (fun ρ => ρ.2.q) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
        (fixed Scenery) Transfer.Prog.empty s) hPrimes (snapshot._proof_8 s) = q5.q) ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery)
        (fixed Scenery) Transfer.Prog.empty s) q38 (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Scenery) s) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) q38) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial) (fun ρ =>
        ρ.2.dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) q38) (fixed Scenery) s Scenery (Transfer.tr_std (Type 2) Scenery) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial) (fun ρ => ρ.2.dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) q38) (Transfer.Prog.fits ((_ : PUnit.{1}) × Scenery) (fun ρ => Gate.Dial)
        (fun ρ => ρ.2.dial) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) q38 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Scenery)
        (fixed Scenery) Transfer.Prog.empty s (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Gate.Dial))) = x ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => ρ.2.pad)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Scenery) s) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Scenery)
        (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ)) (fixed Scenery) s Scenery (Transfer.tr_std (Type 2) Scenery) fun y h =>
        Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ)) (Transfer.Prog.fits
        ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩)
        (Transfer.Prog.models_push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = padCount ∧ Transfer.Prog.readProp
        ((_ : PUnit.{1}) × Scenery) (fun ρ => Scenery.Privileges ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) ∧ Transfer.Prog.readProp
        ((_ : (ρ : (_ : PUnit.{1}) × Gate.Dial) × Stock ρ.2.d) × Scenery) (fun ρ => ρ.1.2 ≍ ρ.2.stock) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Gate.Dial) × Stock ρ.2.d) (fun ρ => Scenery) (fixed Scenery) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Stock ρ.2.d) q57 q49 S) s)) (fun i s => (s.toStationField = q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run
        (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i))))))))))))))))))))) ∧ s.kit ≍ q9 (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run
        (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i))))))))))))))))))) ∧ s.K0 = q71 (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i)))))))))) ∧ s.dial.n = q185
        (q199.run i) ∧ s.bar = q30 (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i)))))))))))))) ∧ s.L = q17 (q19.run (q24.run (q28.run (q34.run
        (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i))))))))))))))))) ∧ s.primes = q21 (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run
        (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i)))))))))))))))) ∧ s.q = q26 (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run
        (q183.run (q199.run i)))))))))))))))) ∧ s.dial = q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i))))))))))))) ∧ s.pad = q13 (q15.run (q19.run
        (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i)))))))))))))))))) ∧ Scenery.Privileges s ∧ q55 (q62.run (q69.run (q74.run
        (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run i)))))))))))) ≍ s.stock) (@Transfer.tr_std q199.stage (Type 2) Scenery) q282 :);
        have q294 : (∀ (q284 : ShelfModel.Sample), ∃ s, (s.toStationField = q2 (q6.run (q8.run (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run
          (q176.run (q181.run (q183.run (q199.run q284))))))))))))))))))))) ∧ s.kit ≍ q9 (q11.run (q15.run (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run
          (q181.run (q183.run (q199.run q284))))))))))))))))))) ∧ s.K0 = q71 (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run q284)))))))))) ∧ s.dial.n = q185 (q199.run q284) ∧ s.bar = q30
          (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run q284)))))))))))))) ∧ s.L = q17 (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run
          (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run q284))))))))))))))))) ∧ s.primes = q21 (q24.run (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run
          (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run q284)))))))))))))))) ∧ s.q = q26 (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run
          (q199.run q284)))))))))))))))) ∧ s.dial = q36 (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run q284))))))))))))) ∧ s.pad = q13 (q15.run (q19.run (q24.run
          (q28.run (q34.run (q54.run (q62.run (q69.run (q74.run (q80.run (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run q284)))))))))))))))))) ∧ Scenery.Privileges s ∧ q55 (q62.run (q69.run (q74.run (q80.run
          (q107.run (q122.run (q143.run (q167.run (q176.run (q181.run (q183.run (q199.run q284)))))))))))) ≍ s.stock) := (fun (q284 : ShelfModel.Sample) => let q285 := (q181.run (q183.run (q199.run q284)) :); let q286 := (q167.run
        (q176.run q285) :); let q287 := (q143.run q286 :); let q288 := (q122.run q287 :); let q289 := (q107.run q288 :); let q290 := (q80.run q289 :); let q291 := (q74.run q290 :); let q292 := (q69.run q291 :); (q0 _ (q9 (q11.run (q15.run
        (q19.run (q24.run (q28.run (q34.run (q54.run (q62.run q292))))))))) _ _ _ _ _ _ _ (q63 q292) (q70 q291) _ (q75 q290) (q81 q289) (q108 q288) (q123 q287) (q144 q286) (q168 (q176.run q285)) (q177 q285) (q182 (q183.run (q199.run q284)))
        (q184 (q199.run q284)) _ (q200 q284) :) :); (Transfer.doneBase q199.stage _ (Transfer.finish _ _ q283 q294) :) :); (Transfer.dischargeProof _ _ _ n _ (Transfer.tr_eq _ _ _ _ _ _ q198 q186) q296 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q183.stage Type ℕ) q298 :) :); (Transfer.dischargeProof _ _ _ ne _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q178 q176) q181)) q300 :) :);
        (Transfer.dischargeProof _ _ _ fin _ (Transfer.tr_fact (IsHFinite q5.L) _ q180) q302 :) :); (Transfer.dischargeProof _ _ _ mem _ q175 q304 :) :); (Transfer.dischargeProof _ _ _ depth _ (Transfer.tr_and _ _ _ _ q150 q166) q305 :) :);
        (Transfer.dischargeProof _ _ _ prime _ q142 q307 :) :); (Transfer.dischargeProof _ _ _ pad _ q121 q308 :) :); (Transfer.dischargeProof _ _ _ lane _ q106 q309 :) :); (Transfer.dischargeProof _ _ _ nz _
        (Transfer.tr_not _ _ q79) q310 :) :); (Transfer.dischargeProof _ _ _ cost _ q73 q312 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69.stage Type ℝ) q313 :) :); (Transfer.dischargeProof _ _ _ i _ q68 q315 :) :);
        (Transfer.dischargeProof _ _ _ fits _ q61 q316 :) :); (Transfer.discharge _ _ _ _ _ q53 q317 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type Gate.Dial) q318 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q31 q31) q320 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℝ) q322 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q27 q27) q324 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type Nat.Primes) q326 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q22 q22) q328 :) :); (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ Type _))) q330 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q332 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q334 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q336 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q338 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q340 :) :); (Transfer.discharge _ _ (NF.kits q5.k) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q342 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q344 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q346 :)
      exact Transfer.doneClose _ _ q348); clear cost i x h S fits veto nz lane pad prime depth mem fin ne n; intro k kit padCount L primes q bar x S fits i capture cost nz lane pad prime depth mem fin ne capture n)
  obtain ⟨H⟩ := host k.K i x.d
  let s : Scenery := {
    toStationField := k
    kit := kit
    L := L
    primes := primes
    q := q
    q_mem := mem
    pad := padCount
    pad_pos := ⟨nz⟩
    bar := bar
    K0 := K0
    dial := x
    stock := S
    fits := fits
    lane_fit := lane
    pad_fit := pad
    prime_fit := prime
    depth_fit := by exact_mod_cast depth
    scene := H.scene
    costs := H.costs
    desk := H.desk
    chart := H.chart }
  have priv : s.Privileges :=
    ⟨uni k.K i H,⟨H.estate,H.spirit⟩⟩
  exact ⟨s,⟨rfl,.rfl,cost.symm,n,rfl,rfl,rfl,rfl⟩,rfl,rfl,priv,.rfl⟩

end OAI.NumberTheory.EllipticRank.Casting
