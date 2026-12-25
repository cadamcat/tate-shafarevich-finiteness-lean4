-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Igneous.Packet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq
open scoped Rack

namespace Radio

def echoes : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).radio.echoes) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.echoes) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                        exact Transfer.doneClose _ _ q8))
def flips : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).radio.flips) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.flips) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                       exact Transfer.doneClose _ _ q8))
def slips : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).radio.slips) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.slips) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                       exact Transfer.doneClose _ _ q8))
def rooms : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).radio.rooms) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.rooms) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                       exact Transfer.doneClose _ _ q8))
def aepBatch : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).radio.aepBatch) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.aepBatch) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                          exact Transfer.doneClose _ _ q8))
def replicas : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).radio.replicas) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.replicas) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                          exact Transfer.doneClose _ _ q8))
def dirty : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).radio.dirty) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.dirty) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                       exact Transfer.doneClose _ _ q8))

theorem echoes_eq : echoes = QN 890 := by
  unfold echoes rack radioCfg; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 capture_6 capture_7 capture_8 capture_9 capture_10 capture_11 capture_12 : ℕ), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := { echoes := capture_6, flips := capture_7, slips := capture_8, rooms := capture_9, aepBatch := capture_10, replicas := capture_11, dirty := capture_12 : RadioCfg } : Rack }.radio.echoes = capture_6 from
                                  (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q10 := powerN 500 5
                                   let q13 := powerN 0 1024
                                   have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q30 rack q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q31
                                     (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.echoes) _ (fixed ℕ) _ q33 (@Transfer.tr_std q30 Type ℕ) :);
                                     (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Rack) q35 :)
                                   let q52 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fun ρ =>
                                     { echoes := ρ.1.1.1.1.1.1.2, flips := ρ.1.1.1.1.1.2, slips := ρ.1.1.1.1.2, rooms := ρ.1.1.1.2, aepBatch := ρ.1.1.2, replicas := ρ.1.2, dirty := ρ.2 }) (Transfer.Prog.push
                                     ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                     (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                     ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 890))
                                     (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000)) (fixed RadioCfg) radioCfg._proof_1
                                   let q54 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                     ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                     ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                     (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (QN 450)) (powerN 500 1000)) q10) q13) (QN 500)) q52
                                   let q56 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                     { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q54 (fixed Rack) rack._proof_1
                                   have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q85 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 450) q4) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                     (QN 450) _ q4 q38 q5 :); have q83 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (powerN 500 1000) q6) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                     (powerN 500 1000) _ q6 q39 q7 :); have q81 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q40 q9 :);
                                     have q79 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 q13 q11) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q41 q12 :); have q77 := (fun
                                     (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 (QN 500) q14) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 500) _ q14 q42 q15 :); have q75 := (fun (q16 : ShelfModel.Sample → ℕ)
                                     (q17 : Rep q1 (QN 890) q16) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 890) _ q16 (@Transfer.Prog.models_empty q1) q17 :); have q73 := (fun (q18 : ShelfModel.Sample → ℕ)
                                     (q19 : Rep q1 (QN 975) q18) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 975) _ q18 q44 q19 :); have q71 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q1
                                     (QN 1100000) q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1100000) _ q20 q45 q21 :); have q69 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q1 (QN 995) q22) =>
                                     have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 995) _ q22 q46 q23 :); have q67 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q1 (QN 1400000) q24) =>
                                     have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1400000) _ q24 q47 q25 :); have q65 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q1 (SlackN 690000000) q26) =>
                                     have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (SlackN 690000000) _ q26 q48 q27 :); have q63 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q1 (QN 50000) q28) =>
                                     have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 50000) _ q28 q49 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ radioCfg._proof_1 _ q50 :);
                                     have q53 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ q52 _ (fun i =>
                                     { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i }) q43 q51 :);
                                     have q55 := (Transfer.Prog.rep_read _ _ _ q54 _ rack._proof_1 _ q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ q56 _ (fun i =>
                                     { levels := q2 i, copies := q4 i, markers := q6 i, breadth := q8 i, width := q11 i, batch := q14 i, radio := { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i } })
                                     (@Transfer.Prog.models_empty q1) q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty q56) _
                                     (Transfer.doneClose _ _ q37) _ q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 q59) (q4 q59) (q6 q59) (q8 q59) (q11 q59) (q14 q59) (q16 q59) (q18 q59) (q20 q59) (q22 q59) (q24 q59) (q26 q59)
                                     (q28 q59) :); have q62 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q58 q17) q61 :); (Transfer.doneBase q1 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :)
                                   exact Transfer.doneClose _ _ q89); intro capture capture capture capture capture capture capture capture capture capture capture capture capture); rfl
theorem flips_eq : flips = QN 975 := by
  unfold flips rack radioCfg; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 capture_6 capture_7 capture_8 capture_9 capture_10 capture_11 capture_12 : ℕ), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := { echoes := capture_6, flips := capture_7, slips := capture_8, rooms := capture_9, aepBatch := capture_10, replicas := capture_11, dirty := capture_12 : RadioCfg } : Rack }.radio.flips = capture_7 from
                                 (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q10 := powerN 500 5
                                  let q13 := powerN 0 1024
                                  have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q30 rack q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q31
                                    (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.flips) _ (fixed ℕ) _ q33 (@Transfer.tr_std q30 Type ℕ) :); (Transfer.doneBase q30 _ q34 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Rack) q35 :)
                                  let q52 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fun ρ =>
                                    { echoes := ρ.1.1.1.1.1.1.2, flips := ρ.1.1.1.1.1.2, slips := ρ.1.1.1.1.2, rooms := ρ.1.1.1.2, aepBatch := ρ.1.1.2, replicas := ρ.1.2, dirty := ρ.2 }) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 890))
                                    (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000)) (fixed RadioCfg) radioCfg._proof_1
                                  let q54 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (QN 450)) (powerN 500 1000)) q10) q13) (QN 500)) q52
                                  let q56 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                    { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q54 (fixed Rack) rack._proof_1
                                  have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q85 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 450) q4) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                    (QN 450) _ q4 q38 q5 :); have q83 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (powerN 500 1000) q6) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                    (powerN 500 1000) _ q6 q39 q7 :); have q81 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q40 q9 :);
                                    have q79 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 q13 q11) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q41 q12 :); have q77 := (fun
                                    (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 (QN 500) q14) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 500) _ q14 q42 q15 :); have q75 := (fun (q16 : ShelfModel.Sample → ℕ)
                                    (q17 : Rep q1 (QN 890) q16) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 890) _ q16 (@Transfer.Prog.models_empty q1) q17 :); have q73 := (fun (q18 : ShelfModel.Sample → ℕ)
                                    (q19 : Rep q1 (QN 975) q18) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 975) _ q18 q44 q19 :); have q71 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q1
                                    (QN 1100000) q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1100000) _ q20 q45 q21 :); have q69 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q1 (QN 995) q22) =>
                                    have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 995) _ q22 q46 q23 :); have q67 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q1 (QN 1400000) q24) =>
                                    have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1400000) _ q24 q47 q25 :); have q65 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q1 (SlackN 690000000) q26) =>
                                    have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (SlackN 690000000) _ q26 q48 q27 :); have q63 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q1 (QN 50000) q28) =>
                                    have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 50000) _ q28 q49 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ radioCfg._proof_1 _ q50 :);
                                    have q53 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ q52 _ (fun i =>
                                    { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i }) q43 q51 :);
                                    have q55 := (Transfer.Prog.rep_read _ _ _ q54 _ rack._proof_1 _ q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ q56 _ (fun i =>
                                    { levels := q2 i, copies := q4 i, markers := q6 i, breadth := q8 i, width := q11 i, batch := q14 i, radio := { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i } })
                                    (@Transfer.Prog.models_empty q1) q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty q56) _
                                    (Transfer.doneClose _ _ q37) _ q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 q59) (q4 q59) (q6 q59) (q8 q59) (q11 q59) (q14 q59) (q16 q59) (q18 q59) (q20 q59) (q22 q59) (q24 q59) (q26 q59)
                                    (q28 q59) :); have q62 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q58 q19) q61 :); (Transfer.doneBase q1 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :)
                                  exact Transfer.doneClose _ _ q89); intro capture capture capture capture capture capture capture capture capture capture capture capture capture); rfl
theorem slips_eq : slips = QN 1100000 := by
  unfold slips rack radioCfg; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 capture_6 capture_7 capture_8 capture_9 capture_10 capture_11 capture_12 : ℕ), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := { echoes := capture_6, flips := capture_7, slips := capture_8, rooms := capture_9, aepBatch := capture_10, replicas := capture_11, dirty := capture_12 : RadioCfg } : Rack }.radio.slips = capture_8 from
                                 (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q10 := powerN 500 5
                                  let q13 := powerN 0 1024
                                  have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q30 rack q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q31
                                    (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.slips) _ (fixed ℕ) _ q33 (@Transfer.tr_std q30 Type ℕ) :); (Transfer.doneBase q30 _ q34 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Rack) q35 :)
                                  let q52 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fun ρ =>
                                    { echoes := ρ.1.1.1.1.1.1.2, flips := ρ.1.1.1.1.1.2, slips := ρ.1.1.1.1.2, rooms := ρ.1.1.1.2, aepBatch := ρ.1.1.2, replicas := ρ.1.2, dirty := ρ.2 }) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 890))
                                    (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000)) (fixed RadioCfg) radioCfg._proof_1
                                  let q54 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (QN 450)) (powerN 500 1000)) q10) q13) (QN 500)) q52
                                  let q56 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                    { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q54 (fixed Rack) rack._proof_1
                                  have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q85 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 450) q4) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                    (QN 450) _ q4 q38 q5 :); have q83 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (powerN 500 1000) q6) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                    (powerN 500 1000) _ q6 q39 q7 :); have q81 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q40 q9 :);
                                    have q79 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 q13 q11) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q41 q12 :); have q77 := (fun
                                    (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 (QN 500) q14) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 500) _ q14 q42 q15 :); have q75 := (fun (q16 : ShelfModel.Sample → ℕ)
                                    (q17 : Rep q1 (QN 890) q16) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 890) _ q16 (@Transfer.Prog.models_empty q1) q17 :); have q73 := (fun (q18 : ShelfModel.Sample → ℕ)
                                    (q19 : Rep q1 (QN 975) q18) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 975) _ q18 q44 q19 :); have q71 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q1
                                    (QN 1100000) q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1100000) _ q20 q45 q21 :); have q69 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q1 (QN 995) q22) =>
                                    have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 995) _ q22 q46 q23 :); have q67 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q1 (QN 1400000) q24) =>
                                    have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1400000) _ q24 q47 q25 :); have q65 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q1 (SlackN 690000000) q26) =>
                                    have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (SlackN 690000000) _ q26 q48 q27 :); have q63 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q1 (QN 50000) q28) =>
                                    have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 50000) _ q28 q49 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ radioCfg._proof_1 _ q50 :);
                                    have q53 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ q52 _ (fun i =>
                                    { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i }) q43 q51 :);
                                    have q55 := (Transfer.Prog.rep_read _ _ _ q54 _ rack._proof_1 _ q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ q56 _ (fun i =>
                                    { levels := q2 i, copies := q4 i, markers := q6 i, breadth := q8 i, width := q11 i, batch := q14 i, radio := { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i } })
                                    (@Transfer.Prog.models_empty q1) q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty q56) _
                                    (Transfer.doneClose _ _ q37) _ q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 q59) (q4 q59) (q6 q59) (q8 q59) (q11 q59) (q14 q59) (q16 q59) (q18 q59) (q20 q59) (q22 q59) (q24 q59) (q26 q59)
                                    (q28 q59) :); have q62 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q58 q21) q61 :); (Transfer.doneBase q1 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :)
                                  exact Transfer.doneClose _ _ q89); intro capture capture capture capture capture capture capture capture capture capture capture capture capture); rfl
theorem rooms_eq : rooms = QN 995 := by
  unfold rooms rack radioCfg; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 capture_6 capture_7 capture_8 capture_9 capture_10 capture_11 capture_12 : ℕ), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := { echoes := capture_6, flips := capture_7, slips := capture_8, rooms := capture_9, aepBatch := capture_10, replicas := capture_11, dirty := capture_12 : RadioCfg } : Rack }.radio.rooms = capture_9 from
                                 (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q10 := powerN 500 5
                                  let q13 := powerN 0 1024
                                  have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q30 rack q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q31
                                    (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.rooms) _ (fixed ℕ) _ q33 (@Transfer.tr_std q30 Type ℕ) :); (Transfer.doneBase q30 _ q34 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Rack) q35 :)
                                  let q52 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fun ρ =>
                                    { echoes := ρ.1.1.1.1.1.1.2, flips := ρ.1.1.1.1.1.2, slips := ρ.1.1.1.1.2, rooms := ρ.1.1.1.2, aepBatch := ρ.1.1.2, replicas := ρ.1.2, dirty := ρ.2 }) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 890))
                                    (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000)) (fixed RadioCfg) radioCfg._proof_1
                                  let q54 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (QN 450)) (powerN 500 1000)) q10) q13) (QN 500)) q52
                                  let q56 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                    { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q54 (fixed Rack) rack._proof_1
                                  have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q85 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 450) q4) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                    (QN 450) _ q4 q38 q5 :); have q83 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (powerN 500 1000) q6) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                    (powerN 500 1000) _ q6 q39 q7 :); have q81 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q40 q9 :);
                                    have q79 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 q13 q11) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q41 q12 :); have q77 := (fun
                                    (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 (QN 500) q14) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 500) _ q14 q42 q15 :); have q75 := (fun (q16 : ShelfModel.Sample → ℕ)
                                    (q17 : Rep q1 (QN 890) q16) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 890) _ q16 (@Transfer.Prog.models_empty q1) q17 :); have q73 := (fun (q18 : ShelfModel.Sample → ℕ)
                                    (q19 : Rep q1 (QN 975) q18) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 975) _ q18 q44 q19 :); have q71 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q1
                                    (QN 1100000) q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1100000) _ q20 q45 q21 :); have q69 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q1 (QN 995) q22) =>
                                    have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 995) _ q22 q46 q23 :); have q67 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q1 (QN 1400000) q24) =>
                                    have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1400000) _ q24 q47 q25 :); have q65 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q1 (SlackN 690000000) q26) =>
                                    have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (SlackN 690000000) _ q26 q48 q27 :); have q63 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q1 (QN 50000) q28) =>
                                    have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 50000) _ q28 q49 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ radioCfg._proof_1 _ q50 :);
                                    have q53 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ q52 _ (fun i =>
                                    { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i }) q43 q51 :);
                                    have q55 := (Transfer.Prog.rep_read _ _ _ q54 _ rack._proof_1 _ q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ q56 _ (fun i =>
                                    { levels := q2 i, copies := q4 i, markers := q6 i, breadth := q8 i, width := q11 i, batch := q14 i, radio := { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i } })
                                    (@Transfer.Prog.models_empty q1) q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty q56) _
                                    (Transfer.doneClose _ _ q37) _ q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 q59) (q4 q59) (q6 q59) (q8 q59) (q11 q59) (q14 q59) (q16 q59) (q18 q59) (q20 q59) (q22 q59) (q24 q59) (q26 q59)
                                    (q28 q59) :); have q62 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q58 q23) q61 :); (Transfer.doneBase q1 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :)
                                  exact Transfer.doneClose _ _ q89); intro capture capture capture capture capture capture capture capture capture capture capture capture capture); rfl
theorem aepBatch_eq : aepBatch = QN 1400000 := by
  unfold aepBatch rack radioCfg; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 capture_6 capture_7 capture_8 capture_9 capture_10 capture_11 capture_12 : ℕ), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := { echoes := capture_6, flips := capture_7, slips := capture_8, rooms := capture_9, aepBatch := capture_10, replicas := capture_11, dirty := capture_12 : RadioCfg } : Rack }.radio.aepBatch = capture_10 from
                                    (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q10 := powerN 500 5
                                     let q13 := powerN 0 1024
                                     have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q30 rack q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                       (fixed Rack) _ rack _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.aepBatch) _ (fixed ℕ) _ q33 (@Transfer.tr_std q30 Type ℕ) :);
                                       (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Rack) q35 :)
                                     let q52 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fun ρ =>
                                       { echoes := ρ.1.1.1.1.1.1.2, flips := ρ.1.1.1.1.1.2, slips := ρ.1.1.1.1.2, rooms := ρ.1.1.1.2, aepBatch := ρ.1.1.2, replicas := ρ.1.2, dirty := ρ.2 }) (Transfer.Prog.push
                                       ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                       (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                       ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                       (QN 890)) (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000)) (fixed RadioCfg) radioCfg._proof_1
                                     let q54 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                       ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                       ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                       (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (QN 450)) (powerN 500 1000)) q10) q13) (QN 500)) q52
                                     let q56 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                       { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q54 (fixed Rack) rack._proof_1
                                     have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q85 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 450) q4) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                       (QN 450) _ q4 q38 q5 :); have q83 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (powerN 500 1000) q6) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                       (powerN 500 1000) _ q6 q39 q7 :); have q81 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q40 q9 :);
                                       have q79 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 q13 q11) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q41 q12 :); have q77 := (fun
                                       (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 (QN 500) q14) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 500) _ q14 q42 q15 :); have q75 := (fun (q16 : ShelfModel.Sample → ℕ)
                                       (q17 : Rep q1 (QN 890) q16) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 890) _ q16 (@Transfer.Prog.models_empty q1) q17 :); have q73 := (fun (q18 : ShelfModel.Sample → ℕ)
                                       (q19 : Rep q1 (QN 975) q18) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 975) _ q18 q44 q19 :); have q71 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q1
                                       (QN 1100000) q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1100000) _ q20 q45 q21 :); have q69 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q1 (QN 995) q22) =>
                                       have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 995) _ q22 q46 q23 :); have q67 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q1 (QN 1400000) q24) =>
                                       have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1400000) _ q24 q47 q25 :); have q65 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q1 (SlackN 690000000) q26) =>
                                       have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (SlackN 690000000) _ q26 q48 q27 :); have q63 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q1 (QN 50000) q28) =>
                                       have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 50000) _ q28 q49 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ radioCfg._proof_1 _ q50 :);
                                       have q53 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ q52 _ (fun i =>
                                       { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i }) q43 q51 :);
                                       have q55 := (Transfer.Prog.rep_read _ _ _ q54 _ rack._proof_1 _ q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ q56 _ (fun i =>
                                       { levels := q2 i, copies := q4 i, markers := q6 i, breadth := q8 i, width := q11 i, batch := q14 i, radio := { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i } })
                                       (@Transfer.Prog.models_empty q1) q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty q56) _
                                       (Transfer.doneClose _ _ q37) _ q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 q59) (q4 q59) (q6 q59) (q8 q59) (q11 q59) (q14 q59) (q16 q59) (q18 q59) (q20 q59) (q22 q59) (q24 q59)
                                       (q26 q59) (q28 q59) :); have q62 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q58 q25) q61 :); (Transfer.doneBase q1 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :)
                                     exact Transfer.doneClose _ _ q89); intro capture capture capture capture capture capture capture capture capture capture capture capture capture); rfl
theorem replicas_eq : replicas = SlackN 690000000 := by
  unfold replicas rack radioCfg; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 capture_6 capture_7 capture_8 capture_9 capture_10 capture_11 capture_12 : ℕ), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := { echoes := capture_6, flips := capture_7, slips := capture_8, rooms := capture_9, aepBatch := capture_10, replicas := capture_11, dirty := capture_12 : RadioCfg } : Rack }.radio.replicas = capture_11 from
                                    (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q10 := powerN 500 5
                                     let q13 := powerN 0 1024
                                     have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q30 rack q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                       (fixed Rack) _ rack _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.replicas) _ (fixed ℕ) _ q33 (@Transfer.tr_std q30 Type ℕ) :);
                                       (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Rack) q35 :)
                                     let q52 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fun ρ =>
                                       { echoes := ρ.1.1.1.1.1.1.2, flips := ρ.1.1.1.1.1.2, slips := ρ.1.1.1.1.2, rooms := ρ.1.1.1.2, aepBatch := ρ.1.1.2, replicas := ρ.1.2, dirty := ρ.2 }) (Transfer.Prog.push
                                       ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                       (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                       ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                       (QN 890)) (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000)) (fixed RadioCfg) radioCfg._proof_1
                                     let q54 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                       ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                       ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                       (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (QN 450)) (powerN 500 1000)) q10) q13) (QN 500)) q52
                                     let q56 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                       { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q54 (fixed Rack) rack._proof_1
                                     have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q85 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 450) q4) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                       (QN 450) _ q4 q38 q5 :); have q83 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (powerN 500 1000) q6) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                       (powerN 500 1000) _ q6 q39 q7 :); have q81 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q40 q9 :);
                                       have q79 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 q13 q11) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q41 q12 :); have q77 := (fun
                                       (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 (QN 500) q14) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 500) _ q14 q42 q15 :); have q75 := (fun (q16 : ShelfModel.Sample → ℕ)
                                       (q17 : Rep q1 (QN 890) q16) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 890) _ q16 (@Transfer.Prog.models_empty q1) q17 :); have q73 := (fun (q18 : ShelfModel.Sample → ℕ)
                                       (q19 : Rep q1 (QN 975) q18) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 975) _ q18 q44 q19 :); have q71 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q1
                                       (QN 1100000) q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1100000) _ q20 q45 q21 :); have q69 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q1 (QN 995) q22) =>
                                       have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 995) _ q22 q46 q23 :); have q67 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q1 (QN 1400000) q24) =>
                                       have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1400000) _ q24 q47 q25 :); have q65 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q1 (SlackN 690000000) q26) =>
                                       have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (SlackN 690000000) _ q26 q48 q27 :); have q63 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q1 (QN 50000) q28) =>
                                       have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 50000) _ q28 q49 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ radioCfg._proof_1 _ q50 :);
                                       have q53 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ q52 _ (fun i =>
                                       { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i }) q43 q51 :);
                                       have q55 := (Transfer.Prog.rep_read _ _ _ q54 _ rack._proof_1 _ q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ q56 _ (fun i =>
                                       { levels := q2 i, copies := q4 i, markers := q6 i, breadth := q8 i, width := q11 i, batch := q14 i, radio := { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i } })
                                       (@Transfer.Prog.models_empty q1) q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty q56) _
                                       (Transfer.doneClose _ _ q37) _ q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 q59) (q4 q59) (q6 q59) (q8 q59) (q11 q59) (q14 q59) (q16 q59) (q18 q59) (q20 q59) (q22 q59) (q24 q59)
                                       (q26 q59) (q28 q59) :); have q62 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q58 q27) q61 :); (Transfer.doneBase q1 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :)
                                     exact Transfer.doneClose _ _ q89); intro capture capture capture capture capture capture capture capture capture capture capture capture capture); rfl
theorem dirty_eq : dirty = QN 50000 := by
  unfold dirty rack radioCfg; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 capture_6 capture_7 capture_8 capture_9 capture_10 capture_11 capture_12 : ℕ), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := { echoes := capture_6, flips := capture_7, slips := capture_8, rooms := capture_9, aepBatch := capture_10, replicas := capture_11, dirty := capture_12 : RadioCfg } : Rack }.radio.dirty = capture_12 from
                                 (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q10 := powerN 500 5
                                  let q13 := powerN 0 1024
                                  have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q30 rack q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q31
                                    (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.dirty) _ (fixed ℕ) _ q33 (@Transfer.tr_std q30 Type ℕ) :); (Transfer.doneBase q30 _ q34 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Rack) q35 :)
                                  let q52 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fun ρ =>
                                    { echoes := ρ.1.1.1.1.1.1.2, flips := ρ.1.1.1.1.1.2, slips := ρ.1.1.1.1.2, rooms := ρ.1.1.1.2, aepBatch := ρ.1.1.2, replicas := ρ.1.2, dirty := ρ.2 }) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 890))
                                    (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000)) (fixed RadioCfg) radioCfg._proof_1
                                  let q54 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                    ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (QN 450)) (powerN 500 1000)) q10) q13) (QN 500)) q52
                                  let q56 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                    { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q54 (fixed Rack) rack._proof_1
                                  have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q85 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 450) q4) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                    (QN 450) _ q4 q38 q5 :); have q83 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (powerN 500 1000) q6) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                    (powerN 500 1000) _ q6 q39 q7 :); have q81 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q40 q9 :);
                                    have q79 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q1 q13 q11) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q41 q12 :); have q77 := (fun
                                    (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 (QN 500) q14) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 500) _ q14 q42 q15 :); have q75 := (fun (q16 : ShelfModel.Sample → ℕ)
                                    (q17 : Rep q1 (QN 890) q16) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 890) _ q16 (@Transfer.Prog.models_empty q1) q17 :); have q73 := (fun (q18 : ShelfModel.Sample → ℕ)
                                    (q19 : Rep q1 (QN 975) q18) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 975) _ q18 q44 q19 :); have q71 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q1
                                    (QN 1100000) q20) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1100000) _ q20 q45 q21 :); have q69 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q1 (QN 995) q22) =>
                                    have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 995) _ q22 q46 q23 :); have q67 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q1 (QN 1400000) q24) =>
                                    have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1400000) _ q24 q47 q25 :); have q65 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q1 (SlackN 690000000) q26) =>
                                    have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (SlackN 690000000) _ q26 q48 q27 :); have q63 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q1 (QN 50000) q28) =>
                                    have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 50000) _ q28 q49 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ radioCfg._proof_1 _ q50 :);
                                    have q53 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ q52 _ (fun i =>
                                    { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i }) q43 q51 :);
                                    have q55 := (Transfer.Prog.rep_read _ _ _ q54 _ rack._proof_1 _ q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ q56 _ (fun i =>
                                    { levels := q2 i, copies := q4 i, markers := q6 i, breadth := q8 i, width := q11 i, batch := q14 i, radio := { echoes := q16 i, flips := q18 i, slips := q20 i, rooms := q22 i, aepBatch := q24 i, replicas := q26 i, dirty := q28 i } })
                                    (@Transfer.Prog.models_empty q1) q55 :); have q58 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty q56) _
                                    (Transfer.doneClose _ _ q37) _ q57 :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 q59) (q4 q59) (q6 q59) (q8 q59) (q11 q59) (q14 q59) (q16 q59) (q18 q59) (q20 q59) (q22 q59) (q24 q59) (q26 q59)
                                    (q28 q59) :); have q62 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q58 q29) q61 :); (Transfer.doneBase q1 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                    (@Transfer.tr_std q1 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q87 :)
                                  exact Transfer.doneClose _ _ q89); intro capture capture capture capture capture capture capture capture capture capture capture capture capture); rfl

theorem echoes_cast : (echoes : ℝˢ) = Q 890 := by
  rw [echoes_eq]; rfl
theorem flips_cast : (flips : ℝˢ) = Q 975 := by
  rw [flips_eq]; rfl
theorem slips_cast : (slips : ℝˢ) = Q 1100000 := by
  rw [slips_eq]; rfl
theorem rooms_cast : (rooms : ℝˢ) = Q 995 := by
  rw [rooms_eq]; rfl
theorem aepBatch_cast : (aepBatch : ℝˢ) = Q 1400000 := by
  rw [aepBatch_eq]; rfl
theorem replicas_cast : (replicas : ℝˢ) = Slack 690000000 := by
  rw [replicas_eq]; rfl
theorem dirty_cast : (dirty : ℝˢ) = Q 50000 := by
  rw [dirty_eq]; rfl

abbrev Dirt := HFin (2 ^ dirty)
abbrev Coin := HFin (2 ^ flips)
abbrev Bank := HFin slips ⟶ᵢ ((Coin ×ᵢ Coin) ×ᵢ (Coin ×ᵢ Coin))

instance : Nonempty Dirt := by (suffices q0 : ∀ (capture : Rack), Nonempty (Fin (Nat.cast (nat_lit 2) ^ capture.radio.dirty)) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Rack) (q8 : Rep q6 rack q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q7
                                     (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.dirty) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Rack) q11 :)
                                   have q24 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                     (Nat.cast 2)) :); have q22 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ dirty _
                                     (fun i => (q2 i).radio.dirty) q5 q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 dirty) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ ((2 ^ dirty : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q2 i).radio.dirty : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q17 :);
                                     have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ (Transfer.tr_nonempty Dirt _ q19) (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :);
                                     (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q22 :)
                                   exact Transfer.doneClose _ _ q24); intro capture); infer_instance
instance : Nonempty Coin := by (suffices q0 : ∀ (capture : Rack), Nonempty (Fin (Nat.cast (nat_lit 2) ^ capture.radio.flips)) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Rack) (q8 : Rep q6 rack q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q7
                                     (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.flips) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Rack) q11 :)
                                   have q24 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                     (Nat.cast 2)) :); have q22 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ flips _
                                     (fun i => (q2 i).radio.flips) q5 q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 flips) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ ((2 ^ flips : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q2 i).radio.flips : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q17 :);
                                     have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ (Transfer.tr_nonempty Coin _ q19) (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :);
                                     (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q22 :)
                                   exact Transfer.doneClose _ _ q24); intro capture); infer_instance

end Radio

variable (E : EC.Env)

abbrev Soundings := HFin Radio.echoes ⟶ᵢ HZMod (masterN E)
abbrev Annex := Marks E ×ᵢ Soundings E

namespace Radio

abbrev Feed := Packet E ×ᵢ Bank

def Feedstock : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Radio.Feedstock (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E))

set_option synthInstance.maxSize 4096 in
instance : HFinite (Feedstock E) := by (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Finite (Rack.Radio.Feedstock capture capture_1) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed
                                             (EC.Job E)) _ (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Radio.Feedstock ρ.1.2 ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ (Feedstock E) _ (fun i => Rack.Radio.Feedstock (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                             Finite ρ.2) _ _ q9 :); have q12 := (fun (q11 : ShelfModel.Sample) => q0 (q2 q11) (q4 q11) :); have q13 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Feedstock E)) _ q10) q12 :);
                                             (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q16 :)
                                           exact Transfer.doneClose _ _ q18); intro capture capture); infer_instance
instance : Nonempty (Feedstock E) := by (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Nonempty (Rack.Radio.Feedstock capture capture_1) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                              (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _
                                              (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Radio.Feedstock ρ.1.2 ρ.2) _ _ q7 :); have q10 := (fun
                                              (q9 : ShelfModel.Sample) => q0 (q2 q9) (q4 q9) :); have q11 := (Transfer.finish _ _ (Transfer.tr_nonempty (Feedstock E) _ q8) q10 :); (Transfer.doneBase q1 _ q11 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q14 :)
                                            exact Transfer.doneClose _ _ q16); intro capture capture); infer_instance

def wordLength : ℕˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => ℕ) (fun ρ => Rack.Radio.wordLength (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed
  (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) (fixed ℕ) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _
                              (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.Radio.wordLength ρ.1.2 ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q11 :)
                            exact Transfer.doneClose _ _ q13))

abbrev Button := HFin (wordLength E)
abbrev Blob := XTR.Packet (Button E)
abbrev Reel := XTR.Lane (Button E) replicas

variable {E}

def feed (p : HPerm (Packet E)) : HPerm (Feedstock E) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × (Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2) ≃ Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Equiv.Perm (Rack.Radio.Feedstock
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ => DFunLike.coe (Rack.Radio.feed (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E)
    (fun ρ => Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2) ≃ Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (HPerm (Packet E)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) p) (HPerm (Feedstock E)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet E) _ (fun i => Rack.Packet (q2 i) (q4 i))
         (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet E) _ (fun i => Rack.Packet (q2 i) (q4 i)) q9 q8 :); have q11 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q23 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Rack.Packet (q2 (q12.run i)) (q4 (q12.run i)) ≃ Rack.Packet (q2 (q12.run i)) (q4 (q12.run i))) (q14 : Rep q12.stage p q13) =>
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E)
         (fixed (EC.Job E)) _ (job E) _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) (HPerm (Packet E)) _ p _ q13 q16 q14 :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Feedstock E) _ (fun i => Rack.Radio.Feedstock (q2 (q12.run i)) (q4 (q12.run i))) (@Transfer.Prog.models_empty q12.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Radio.Feedstock ρ.1.2 ρ.2) _ _ q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Feedstock E) _ (fun i => Rack.Radio.Feedstock (q2 (q12.run i)) (q4 (q12.run i))) q18 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q12.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × (Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2)) (fun ρ => Equiv.Perm (Rack.Radio.Feedstock ρ.1.1.2 ρ.1.2)) (fun ρ => DFunLike.coe (Rack.Radio.feed ρ.1.1.2 ρ.1.2) ρ.2)
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) (HPerm (Packet E)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) p) (HPerm (Feedstock E)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4 (q12.run i)⟩, q13 i⟩) q17 q21 :);
         (Transfer.doneBase q12.stage _ q22 :) :); (Transfer.discharge _ _ (HPerm (Packet E)) _ _ q11 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q25 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q27 :)
       exact Transfer.doneClose _ _ q29))

/-- Packet recoding pulled to reel. -/
def hear (p : HPerm (Packet E)) : HPerm (Reel E) :=
  XTR.relay (XTR.AEP.hact (Feedstock E) (Blob E) aepBatch (feed p))

def duo (d : Dirt) (ω : Reel E) : Pod E := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (Nat.cast (nat_lit 2) ^ (delta% (delta% ρ.1).2).radio.dirty)) × (Fin
  (delta% (delta% (delta% ρ.1).1).2).radio.replicas → (Fin (Rack.Radio.wordLength (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) → Bool) × Bool)) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (Nat.cast
  (nat_lit 2) ^ (delta% (delta% ρ.1).2).radio.dirty)) × (Fin (delta% (delta% (delta% ρ.1).1).2).radio.replicas → (Fin (Rack.Radio.wordLength (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) → Bool) × Bool)) => Rack.Radio.Dirt
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Rack.Radio.Reel (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (Nat.cast
  (nat_lit 2) ^ (delta% (delta% ρ.1).2).radio.dirty)) × (Fin (delta% (delta% (delta% ρ.1).1).2).radio.replicas → (Fin (Rack.Radio.wordLength (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) → Bool) × Bool)) =>
  ((delta% (delta% ρ.1).2), (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (Nat.cast (nat_lit 2) ^ (delta% (delta% ρ.1).2).radio.dirty)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin
  (Nat.cast (nat_lit 2) ^ (delta% (delta% ρ.1).2).radio.dirty)) => Fin (delta% (delta% (delta% ρ.1).1).2).radio.replicas → (Fin (Rack.Radio.wordLength (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) → Bool) × Bool) (Reel E)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) => Fin (Nat.cast (nat_lit 2) ^ (delta% (delta% ρ.1).2).radio.dirty)) Dirt (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun
  (ρ : (_ : PUnit.{1}) × Rack) => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) d) ω) (Pod E) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Rack) (q8 : Rep q6 rack q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                  (fixed Rack) _ rack _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.dirty) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :);
                                                  (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Rack) q11 :)
                                                have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → Rack) (q27 : Rep q25 rack q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                  (fixed Rack) _ rack _ q26 (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.replicas) _ (fixed ℕ) _ q28
                                                  (@Transfer.tr_std q25 Type ℕ) :); (Transfer.doneBase q25 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Rack) q30 :)
                                                have q50 := fun (q38 : ShelfModel.Stage) => have q48 := (fun (q39 : ShelfModel.Sample → Rack) (q40 : Rep q38 rack q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                  (fixed Rack) _ rack _ q39 (@Transfer.Prog.models_empty q38) q40 :); have q46 := (fun (q41 : ShelfModel.Sample → EC.Job E) (q42 : Rep q38 (job E) q41) =>
                                                  have q44 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q41 q43 q42 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                                  Rack.Radio.wordLength ρ.1.2 ρ.2) _ (fixed ℕ) _ q44 (@Transfer.tr_std q38 Type ℕ) :); (Transfer.doneBase q38 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type
                                                  (EC.Job E)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type Rack) q48 :)
                                                have q78 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                                  (Nat.cast 2)) :); have q76 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ dirty _ (fun i => (q2 i).radio.dirty) q5 q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 dirty) _ q16 :);
                                                  have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ dirty : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q2 i).radio.dirty : (ShelfModel.Sample → ℕ)) :)
                                                  (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q75 := (fun (q20 : Reidx q1) (q21 : ((i : ShelfModel.Sample) → Fin
                                                  (Nat.cast 2 ^ (q2 (q20.run i)).radio.dirty) :)) (q22 : Rep q20.stage d q21) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q20.run i))
                                                  (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q3 q20) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q33 :); have q35 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℕ) (fixed ℕ) _ replicas _ (fun i => (q2 (q20.run i)).radio.replicas) (@Transfer.Prog.models_empty q20.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin replicas) _ (fun i => Fin (q2 (q20.run i)).radio.replicas)
                                                  (@Transfer.Prog.models_empty q20.stage) q36 :); have q73 := (fun (q23 : ShelfModel.Sample → EC.Job E) (q24 : Rep q20.stage (job E) q23) => have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  EC.Job E) (fixed (EC.Job E)) _ (job E) _ q23 q33 q24 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q51 :); have q53 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℕ) (fixed ℕ) _ (wordLength E) _ (fun i => Rack.Radio.wordLength (q2 (q20.run i)) (q23 i)) (@Transfer.Prog.models_empty q20.stage) q52 :); have q54 := (Transfer.Prog.rep_readType _
                                                  (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Button E) _ (fun i => Fin (Rack.Radio.wordLength (q2 (q20.run i))
                                                  (q23 i))) (@Transfer.Prog.models_empty q20.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ XTR.Bit _ (fun i => Bool) q55
                                                  (@Transfer.tr_std q20.stage Type Bool) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ (XTR.Packet (Button E)) _ (fun i => Fin (Rack.Radio.wordLength (q2 (q20.run i)) (q23 i)) → Bool) (@Transfer.Prog.models_empty q20.stage) q57 :);
                                                  have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ XTR.Bit _ (fun i => Bool) q58 (@Transfer.tr_std q20.stage Type Bool) :);
                                                  have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (XTR.Packet
                                                  (Button E)) XTR.Bit) _ (fun i => (Fin (Rack.Radio.wordLength (q2 (q20.run i)) (q23 i)) → Bool) × Bool) q37 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  ρ.1.2 → ρ.2) _ _ q61 :); have q72 := (fun (q63 : Reidx q20.stage) (q64 : (i : ShelfModel.Sample) → Fin (q2 (q20.run (q63.run i))).radio.replicas → (Fin (Rack.Radio.wordLength (q2 (q20.run
                                                  (q63.run i))) (q23 (q63.run i))) → Bool) × Bool) (q65 : Rep q63.stage ω q64) => have q66 := (Transfer.Prog.models_push _ ((fun ρ => Fin
                                                  (Nat.cast 2 ^ ρ.1.2.radio.dirty) : ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E → Type)) :) Dirt _ d _ (fun i => q21 (q63.run i)) (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q20) q63)) (@Rep.reidx _ _ _ _ q23 q24 q63))
                                                  (@Rep.reidx _ _ _ d q21 q22 q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool)
                                                  (Reel E) _ ω _ q64 q66 q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q20.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage)
                                                  (Rep.reidx (Rep.reidx q3 q20) q63) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q23 (q63.run i)) q68 (Rep.reidx q24 q63) :);
                                                  have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q69 :); have q71 := (@Transfer.Prog.fits q63.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin
                                                  (Nat.cast 2 ^ ρ.1.2.radio.dirty)) × (Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) :) (fun ρ =>
                                                  Rack.Radio.Dirt ρ.1.1.1.2 × Rack.Radio.Reel ρ.1.1.1.2 ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin
                                                  (Nat.cast 2 ^ ρ.1.2.radio.dirty)) (fun ρ => Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) (Reel E) (Transfer.Prog.push
                                                  ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (Nat.cast 2 ^ ρ.1.2.radio.dirty)) Dirt (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) d) ω :) (Pod E) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q20.run (q63.run i))⟩, q23 (q63.run i)⟩, q21
                                                  (q63.run i)⟩, q64 i⟩) q67 q70 :); (Transfer.doneBase q63.stage _ q71 :) :); (Transfer.discharge _ _ (Reel E) _ _ q62 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q20.stage Type (EC.Job E)) q73 :) :); (Transfer.discharge _ _ Dirt _ _ q19 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q76 :)
                                                exact Transfer.doneClose _ _ q78))
def peel (b : Pod E) : Dirt ×ᵢ Reel E := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Pod (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Rack.Pod (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))
  (fun ρ => (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Pod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Pod E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) b) (ProdObj Dirt (Reel E)) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Rack) (q19 : Rep q17 rack q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                (fixed Rack) _ rack _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.dirty) _ (fixed ℕ) _ q20
                                                (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Rack) q22 :)
                                              let q30 := GermKit.U.standard Type
                                              have q39 := fun (q32 : ShelfModel.Stage) => have q37 := (fun (q33 : ShelfModel.Sample → Rack) (q34 : Rep q32 rack q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                (fixed Rack) _ rack _ q33 (@Transfer.Prog.models_empty q32) q34 :); have q36 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.replicas) _ (fixed ℕ) _ q35
                                                (@Transfer.tr_std q32 Type ℕ) :); (Transfer.doneBase q32 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Rack) q37 :)
                                              have q56 := fun (q44 : ShelfModel.Stage) => have q54 := (fun (q45 : ShelfModel.Sample → Rack) (q46 : Rep q44 rack q45) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                (fixed Rack) _ rack _ q45 (@Transfer.Prog.models_empty q44) q46 :); have q52 := (fun (q47 : ShelfModel.Sample → EC.Job E) (q48 : Rep q44 (job E) q47) =>
                                                have q50 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q47 q49 q48 :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                                Rack.Radio.wordLength ρ.1.2 ρ.2) _ (fixed ℕ) _ q50 (@Transfer.tr_std q44 Type ℕ) :); (Transfer.doneBase q44 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type
                                                (EC.Job E)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type Rack) q54 :)
                                              have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q72 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _
                                                (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q7 :); have q71 := (fun (q9 : Reidx q1)
                                                (q10 : (i : ShelfModel.Sample) → Rack.Pod (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage b q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _
                                                (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q4
                                                (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) (Pod E) _ b _ q10 q13 q11 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℕ (Nat.cast 2)) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                                (Transfer.doneClose _ _ q24) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ dirty _ (fun i => (q2 (q9.run i)).radio.dirty) q16 q25 :);
                                                have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 dirty) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ dirty : (Obj.El
                                                (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q2 (q9.run i)).radio.dirty : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q9.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _
                                                (fun ρ => Fin ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ Dirt _ (fun i => Fin (Nat.cast 2 ^ (q2 (q9.run i)).radio.dirty) :)
                                                (@Transfer.Prog.models_empty q9.stage) q29 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q12 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                (fixed ℕ) _ replicas _ (fun i => (q2 (q9.run i)).radio.replicas) (@Transfer.Prog.models_empty q9.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :);
                                                have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ (HFin replicas) _ (fun i => Fin (q2 (q9.run i)).radio.replicas) (@Transfer.Prog.models_empty q9.stage) q42 :);
                                                have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q13 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (wordLength E) _ (fun i =>
                                                Rack.Radio.wordLength (q2 (q9.run i)) (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q58 :);
                                                have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ (Button E) _ (fun i => Fin (Rack.Radio.wordLength (q2 (q9.run i)) (q4 (q9.run i))))
                                                (@Transfer.Prog.models_empty q9.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ XTR.Bit _ (fun i => Bool) q60 (@Transfer.tr_std q9.stage Type Bool) :);
                                                have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ (XTR.Packet (Button E)) _ (fun i => Fin
                                                (Rack.Radio.wordLength (q2 (q9.run i)) (q4 (q9.run i))) → Bool) (@Transfer.Prog.models_empty q9.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ XTR.Bit _
                                                (fun i => Bool) q63 (@Transfer.tr_std q9.stage Type Bool) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Type) q30 _ (ProdObj (XTR.Packet (Button E)) XTR.Bit) _ (fun i => (Fin (Rack.Radio.wordLength (q2 (q9.run i)) (q4 (q9.run i))) → Bool) × Bool) q43 q65 :);
                                                have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ (Reel E) _ (fun i => Fin (q2
                                                (q9.run i)).radio.replicas → (Fin (Rack.Radio.wordLength (q2 (q9.run i)) (q4 (q9.run i))) → Bool) × Bool) q31 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Pod ρ.1.2 ρ.2) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => ρ.2)
                                                (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Pod ρ.1.2 ρ.2) (Pod E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) b) (ProdObj Dirt (Reel E)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4
                                                (q9.run i)⟩, q10 i⟩) q14 q69 :); (Transfer.doneBase q9.stage _ q70 :) :); (Transfer.discharge _ _ (Pod E) _ _ q8 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
                                                (EC.Job E)) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q74 :)
                                              exact Transfer.doneClose _ _ q76))

theorem hearPod_duo (p : HPerm (Packet E)) (d : Dirt) (ω : Reel E) :
    hearPod p (duo d ω) = duo d (hear p ω) := by
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E) (p : Rack.Packet capture capture_1 ≃ Rack.Packet capture capture_1) (d : Fin (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) capture.radio.dirty)) (ω : Fin capture.radio.replicas → (Fin
     (Rack.Radio.wordLength capture capture_1) → Bool) × Bool), Eq (α := Rack.Pod capture capture_1) (DFunLike.coe (F := Rack.Pod capture capture_1 ≃ Rack.Pod capture capture_1) (β := fun (x : Rack.Pod capture capture_1) =>
     Rack.Pod capture capture_1) (DFunLike.coe (F := Equiv.Perm (Rack.Packet capture capture_1) →* Equiv.Perm (Rack.Pod capture capture_1)) (β := fun (x : Equiv.Perm (Rack.Packet capture capture_1)) => Equiv.Perm
     (Rack.Pod capture capture_1)) Rack.hearPod p : Equiv.Perm (Rack.Pod capture capture_1)) (d, ω) : Rack.Pod capture capture_1) ((d, DFunLike.coe (F := (Fin capture.radio.replicas → (Fin
     (Rack.Radio.wordLength capture capture_1) → Bool) × Bool) ≃ (Fin capture.radio.replicas → (Fin (Rack.Radio.wordLength capture capture_1) → Bool) × Bool)) (β := fun (x : Fin capture.radio.replicas → (Fin
     (Rack.Radio.wordLength capture capture_1) → Bool) × Bool) => Fin capture.radio.replicas → (Fin (Rack.Radio.wordLength capture capture_1) → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin capture.radio.replicas)) (Equiv.prodCongr
     (DFunLike.coe (F := Equiv.Perm (Rack.Radio.Feedstock capture capture_1) →* Equiv.Perm (Fin (Rack.Radio.wordLength capture capture_1) → Bool)) (α := Equiv.Perm (Rack.Radio.Feedstock capture capture_1)) (β := fun (x : Equiv.Perm
     (Rack.Radio.Feedstock capture capture_1)) => Equiv.Perm (Fin (Rack.Radio.wordLength capture capture_1) → Bool)) (XTR.AEP.act (Rack.Radio.Feedstock capture capture_1) (Fin
     (Rack.Radio.wordLength capture capture_1) → Bool) capture.radio.aepBatch) (DFunLike.coe (β := fun (x : Equiv.Perm (Rack.Packet capture capture_1)) => Equiv.Perm (Rack.Radio.Feedstock capture capture_1))
     (Rack.Radio.feed capture capture_1) p : Equiv.Perm (Rack.Radio.Feedstock capture capture_1))) (Equiv.refl Bool))) ω) : Rack.Radio.Dirt capture × Rack.Radio.Reel capture capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Rack
      let q7 := job E
      let q8 := GermKit.U.standard Type
      let q9 := Packet E
      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q28 := fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → Rack) (q23 : Rep q21 rack q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.dirty) _ (fixed ℕ) _ q24 (@Transfer.tr_std q21 Type ℕ) :); (Transfer.doneBase q21 _ q25 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Rack) q26 :)
      have q45 := fun (q38 : ShelfModel.Stage) => have q43 := (fun (q39 : ShelfModel.Sample → Rack) (q40 : Rep q38 rack q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q39
        (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.replicas) _ (fixed ℕ) _ q41 (@Transfer.tr_std q38 Type ℕ) :); (Transfer.doneBase q38 _ q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type Rack) q43 :)
      have q63 := fun (q51 : ShelfModel.Stage) => have q61 := (fun (q52 : ShelfModel.Sample → Rack) (q53 : Rep q51 rack q52) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q52
        (@Transfer.Prog.models_empty q51) q53 :); have q59 := (fun (q54 : ShelfModel.Sample → EC.Job E) (q55 : Rep q51 q7 q54) => have q57 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q7 _ q54 q56 q55 :);
        have q58 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.Radio.wordLength ρ.1.2 ρ.2) _ (fixed ℕ) _ q57 (@Transfer.tr_std q51 Type ℕ) :); (Transfer.doneBase q51 _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q51 Type (EC.Job E)) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type Rack) q61 :)
      let q67 := Button E
      let q71 := XTR.Packet q67
      let q75 := ProdObj q71 XTR.Bit
      let q81 := Reel E
      let q82 := Pod E
      have q83 := @HEquiv.eval._proof_1 q82 q82 (hearPod p) (duo d ω)
      have q133 := fun (q91 : ShelfModel.Stage) => have q131 := (fun (q92 : ShelfModel.Sample → Rack) (q93 : Rep q91 rack q92) => have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 dirty) _
        (@Transfer.Prog.models_push q91 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q91 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q91) (@Transfer.tr_std q91 ℕ _)) (@Transfer.Prog.rep_read q91 _ _ _ _ _
        (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push q91 (PUnit.{1}) _ q4 _ _ _ q92 (@Transfer.Prog.models_empty q91) q93))) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ dirty : (Obj.El
        (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q92 i).radio.dirty : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q91) q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q95 :); have q130 := (fun
        (q97 : Reidx q91) (q98 : ((i : ShelfModel.Sample) → Fin (Nat.cast 2 ^ (q92 (q97.run i)).radio.dirty) :)) (q99 : Rep q97.stage d q98) => have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ replicas _ (fun i => (q92
        (q97.run i)).radio.replicas) (@Transfer.Prog.models_empty q97.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q45) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q97.stage)
        (@Rep.reidx q91 q4 _ _ q92 q93 q97))) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin replicas) _ (fun i => Fin (q92
        (q97.run i)).radio.replicas) (@Transfer.Prog.models_empty q97.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q92 (q97.run i)) (@Transfer.Prog.models_empty q97.stage)
        (Rep.reidx q93 q97) :); have q128 := (fun (q100 : ShelfModel.Sample → EC.Job E) (q101 : Rep q97.stage q7 q100) => have q106 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q7 _ q100 q105 q101 :);
        have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (wordLength E) _ (fun i => Rack.Radio.wordLength (q92 (q97.run i)) (q100 i))
        (@Transfer.Prog.models_empty q97.stage) q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q67 _ (fun i => Fin (Rack.Radio.wordLength
        (q92 (q97.run i)) (q100 i))) (@Transfer.Prog.models_empty q97.stage) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ XTR.Bit _ (fun i => Bool) q110 (@Transfer.tr_std q97.stage Type Bool) :);
        have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q71 _ (fun i => Fin (Rack.Radio.wordLength (q92 (q97.run i)) (q100 i)) → Bool)
        (@Transfer.Prog.models_empty q97.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ XTR.Bit _ (fun i => Bool) q113 (@Transfer.tr_std q97.stage Type Bool) :); have q115 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q75 _ (fun i => (Fin (Rack.Radio.wordLength (q92 (q97.run i)) (q100 i)) → Bool) × Bool) q104 q115 :);
        have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q116 :); have q127 := (fun (q118 : Reidx q97.stage) (q119 : (i : ShelfModel.Sample) → Fin (q92 (q97.run (q118.run i))).radio.replicas → (Fin
        (Rack.Radio.wordLength (q92 (q97.run (q118.run i))) (q100 (q118.run i))) → Bool) × Bool) (q120 : Rep q118.stage ω q119) => have q121 := (Transfer.Prog.models_push _ ((fun ρ => Fin
        (Nat.cast 2 ^ ρ.1.2.radio.dirty) : ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E → Type)) :) Dirt _ d _ (fun i => q98 (q118.run i)) (@Transfer.Prog.models_push _ _ _ _ _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q93 q97) q118)) (@Rep.reidx _ _ _ q7 q100 q101 q118)) (@Rep.reidx _ _ _ d q98 q99 q118) :); have q122 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) q81 _ ω _ q119 q121 q120 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q92 (q97.run (q118.run i)))
        (@Transfer.Prog.models_empty q118.stage) (Rep.reidx (Rep.reidx q93 q97) q118) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q7 _ (fun i => q100 (q118.run i)) q123 (Rep.reidx q101 q118) :);
        have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q124 :); have q126 := (@Transfer.Prog.fits q118.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin
        (Nat.cast 2 ^ ρ.1.2.radio.dirty)) × (Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) :) (fun ρ => Rack.Radio.Dirt ρ.1.1.1.2 × Rack.Radio.Reel ρ.1.1.1.2 ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (Nat.cast 2 ^ ρ.1.2.radio.dirty)) (fun ρ => Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) q81 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (Nat.cast 2 ^ ρ.1.2.radio.dirty)) Dirt (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Rack) q4 Transfer.Prog.empty rack) q7) d) ω :) q82 (fun i => ⟨⟨⟨⟨PUnit.unit, q92 (q97.run (q118.run i))⟩, q100 (q118.run i)⟩, q98 (q118.run i)⟩, q119 i⟩) q122 q125 :); (Transfer.doneBase q118.stage _ q126 :) :);
        (Transfer.discharge _ _ q81 _ _ q117 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97.stage Type (EC.Job E)) q128 :) :); (Transfer.discharge _ _ Dirt _ _ q96 q130 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 Type Rack) q131 :)
      let q166 := HEquiv.eval (hear p) ω
      have q179 := fun (q136 : ShelfModel.Stage) => have q177 := (fun (q137 : ShelfModel.Sample → Rack) (q138 : Rep q136 rack q137) => have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 dirty) _
        (@Transfer.Prog.models_push q136 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q136 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q136) (@Transfer.tr_std q136 ℕ _)) (@Transfer.Prog.rep_read q136 _ _ _ _ _
        (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push q136 (PUnit.{1}) _ q4 _ _ _ q137 (@Transfer.Prog.models_empty q136) q138))) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ dirty : (Obj.El
        (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q137 i).radio.dirty : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q136) q139 :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q140 :); have q176 := (fun
        (q142 : Reidx q136) (q143 : ((i : ShelfModel.Sample) → Fin (Nat.cast 2 ^ (q137 (q142.run i)).radio.dirty) :)) (q144 : Rep q142.stage d q143) => have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ replicas _ (fun i =>
        (q137 (q142.run i)).radio.replicas) (@Transfer.Prog.models_empty q142.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q45) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q142.stage) (@Rep.reidx q136 q4 _ _ q137 q138 q142))) :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
        (HFin replicas) _ (fun i => Fin (q137 (q142.run i)).radio.replicas) (@Transfer.Prog.models_empty q142.stage) q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q137 (q142.run i))
        (@Transfer.Prog.models_empty q142.stage) (Rep.reidx q138 q142) :); have q174 := (fun (q145 : ShelfModel.Sample → EC.Job E) (q146 : Rep q142.stage q7 q145) => have q151 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed
        (EC.Job E)) _ q7 _ q145 q150 q146 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (wordLength E) _ (fun i =>
        Rack.Radio.wordLength (q137 (q142.run i)) (q145 i)) (@Transfer.Prog.models_empty q142.stage) q152 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q67 _ (fun i => Fin (Rack.Radio.wordLength (q137 (q142.run i)) (q145 i))) (@Transfer.Prog.models_empty q142.stage) q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ XTR.Bit _ (fun i => Bool) q155
        (@Transfer.tr_std q142.stage Type Bool) :); have q157 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q71 _ (fun i => Fin (Rack.Radio.wordLength
        (q137 (q142.run i)) (q145 i)) → Bool) (@Transfer.Prog.models_empty q142.stage) q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ XTR.Bit _ (fun i => Bool) q158 (@Transfer.tr_std q142.stage Type Bool) :);
        have q160 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q75 _ (fun i => (Fin (Rack.Radio.wordLength (q137 (q142.run i))
        (q145 i)) → Bool) × Bool) q149 q160 :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q161 :); have q173 := (fun (q163 : Reidx q142.stage) (q164 : (i : ShelfModel.Sample) → Fin (q137 (q142.run
        (q163.run i))).radio.replicas → (Fin (Rack.Radio.wordLength (q137 (q142.run (q163.run i))) (q145 (q163.run i))) → Bool) × Bool) (q165 : Rep q163.stage q166 q164) => have q167 := (Transfer.Prog.models_push _ ((fun ρ => Fin
        (Nat.cast 2 ^ ρ.1.2.radio.dirty) : ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E → Type)) :) Dirt _ d _ (fun i => q143 (q163.run i)) (@Transfer.Prog.models_push _ _ _ _ _ q7 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q138 q142) q163)) (@Rep.reidx _ _ _ q7 q145 q146 q163)) (@Rep.reidx _ _ _ d q143 q144 q163) :); have q168 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) q81 _ q166 _ q164 q167 q165 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q137 (q142.run (q163.run i)))
        (@Transfer.Prog.models_empty q163.stage) (Rep.reidx (Rep.reidx q138 q142) q163) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q7 _ (fun i => q145 (q163.run i)) q169 (Rep.reidx q146 q163) :);
        have q171 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q170 :); have q172 := (@Transfer.Prog.fits q163.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin
        (Nat.cast 2 ^ ρ.1.2.radio.dirty)) × (Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) :) (fun ρ => Rack.Radio.Dirt ρ.1.1.1.2 × Rack.Radio.Reel ρ.1.1.1.2 ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (Nat.cast 2 ^ ρ.1.2.radio.dirty)) (fun ρ => Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) q81 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (Nat.cast 2 ^ ρ.1.2.radio.dirty)) Dirt (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Rack) q4 Transfer.Prog.empty rack) q7) d) q166 :) q82 (fun i => ⟨⟨⟨⟨PUnit.unit, q137 (q142.run (q163.run i))⟩, q145 (q163.run i)⟩, q143 (q163.run i)⟩, q164 i⟩) q168 q171 :); (Transfer.doneBase q163.stage _ q172 :) :);
        (Transfer.discharge _ _ q81 _ _ q162 q173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q142.stage Type (EC.Job E)) q174 :) :); (Transfer.discharge _ _ Dirt _ _ q141 q176 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q136 Type Rack) q177 :)
      let q191 := Feedstock E
      let q192 := XTR.AEP.hact q191 (Blob E) aepBatch (feed p)
      have q198 := XTR.AEP.hact._proof_1 q191 (Blob E) aepBatch (feed p)
      have q206 := fun (q199 : ShelfModel.Stage) => have q204 := (fun (q200 : ShelfModel.Sample → Rack) (q201 : Rep q199 rack q200) => have q202 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q200
        (@Transfer.Prog.models_empty q199) q201 :); have q203 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.radio.aepBatch) _ (fixed ℕ) _ q202 (@Transfer.tr_std q199 Type ℕ) :); (Transfer.doneBase q199 _ q203 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q199 Type Rack) q204 :)
      have q238 := fun (q211 : ShelfModel.Stage) => have q236 := (fun (q212 : ShelfModel.Sample → Rack) (q213 : Rep q211 rack q212) => have q216 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q212
        (@Transfer.Prog.models_empty q211) q213 :); have q234 := (fun (q214 : ShelfModel.Sample → EC.Job E) (q215 : Rep q211 q7 q214) => have q217 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed
        (EC.Job E)) _ q7 _ q214 q216 q215 :); have q218 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => Rack.Packet (q212 i)
        (q214 i)) (@Transfer.Prog.models_empty q211) q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => Rack.Packet (q212 i) (q214 i)) q219 q218 :); have q221 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q220 :); have q233 := (fun (q222 : Reidx q211) (q223 : (i : ShelfModel.Sample) → Rack.Packet (q212 (q222.run i)) (q214 (q222.run i)) ≃ Rack.Packet (q212 (q222.run i)) (q214 (q222.run i)))
        (q224 : Rep q222.stage p q223) => have q225 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q212 (q222.run i)) (@Transfer.Prog.models_empty q222.stage) (Rep.reidx q213 q222) :);
        have q226 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q7 _ (fun i => q214 (q222.run i)) q225 (Rep.reidx q215 q222) :); have q227 := (Transfer.Prog.models_push _ (fun ρ =>
        Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) (HPerm q9) _ p _ q223 q226 q224 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q191 _ (fun i => Rack.Radio.Feedstock (q212 (q222.run i)) (q214 (q222.run i)))
        (@Transfer.Prog.models_empty q222.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q226) :); have q229 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Radio.Feedstock ρ.1.2 ρ.2) _ _ q226 :); have q230 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q191 _ (fun i => Rack.Radio.Feedstock (q212 (q222.run i)) (q214 (q222.run i))) q228 q229 :); have q231 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q230 :);
        have q232 := (@Transfer.Prog.fits q222.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × (Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2)) (fun ρ => Equiv.Perm (Rack.Radio.Feedstock ρ.1.1.2 ρ.1.2)) (fun ρ => DFunLike.coe
        (Rack.Radio.feed ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) (HPerm q9) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E)
        (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q4 Transfer.Prog.empty rack) q7) p) (HPerm q191) (fun i => ⟨⟨⟨PUnit.unit, q212 (q222.run i)⟩, q214 (q222.run i)⟩, q223 i⟩) q227 q231 :);
        (Transfer.doneBase q222.stage _ q232 :) :); (Transfer.discharge _ _ (HPerm q9) _ _ q221 q233 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q211 Type (EC.Job E)) q234 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q211 Type Rack) q236 :)
      have q261 := fun (q1 : ShelfModel.Stage) => have q259 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q257 := (fun (q5 : ShelfModel.Sample → EC.Job E) (q6 : Rep q1 q7 q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q7 _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Rack.Packet ρ.1.2 ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q9 _ (fun i => Rack.Packet (q2 i) (q5 i)) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q9 _ (fun i => Rack.Packet (q2 i) (q5 i)) q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q14 :); have q256 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Rack.Packet (q2
        (q16.run i)) (q5 (q16.run i)) ≃ Rack.Packet (q2 (q16.run i)) (q5 (q16.run i))) (q18 : Rep q16.stage p q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℕ (Nat.cast 2)) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
        (Rep.reidx q3 q16) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ dirty _ (fun i => (q2
        (q16.run i)).radio.dirty) q20 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 dirty) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ dirty : (Obj.El
        (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ (q2 (q16.run i)).radio.dirty : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q16.stage) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :);
        have q255 := (fun (q35 : Reidx q16.stage) (q36 : ((i : ShelfModel.Sample) → Fin (Nat.cast 2 ^ (q2 (q16.run (q35.run i))).radio.dirty) :)) (q37 : Rep q35.stage d q36) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        Rack) q4 _ rack _ (fun i => q2 (q16.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q3 q16) q35) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ replicas _ (fun i => (q2 (q16.run (q35.run i))).radio.replicas) (@Transfer.Prog.models_empty q35.stage) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin replicas) _ (fun i => Fin (q2 (q16.run (q35.run i))).radio.replicas) (@Transfer.Prog.models_empty q35.stage) q49 :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ (@Transfer.Prog.models_push _ _ _ _ _ q7 _ _ q46 (@Rep.reidx _ _ _ q7 _ (@Rep.reidx q1 _ _ q7 q5 q6 q16) q35)) :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (wordLength E) _ (fun i => Rack.Radio.wordLength (q2 (q16.run (q35.run i))) (q5 (q16.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q67 _ (fun i => Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run i))) (q5 (q16.run (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q66 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ XTR.Bit _ (fun i => Bool) q68 (@Transfer.tr_std q35.stage Type Bool) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q71 _ (fun i => Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run i))) (q5 (q16.run (q35.run i)))) → Bool) (@Transfer.Prog.models_empty q35.stage) q70 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ XTR.Bit _ (fun i => Bool) q72 (@Transfer.tr_std q35.stage Type Bool) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q73 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q75 _ (fun i => (Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run i))) (q5 (q16.run (q35.run i)))) → Bool) × Bool) q50 q74 :); have q77 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q254 := (fun (q78 : Reidx q35.stage) (q79 : (i : ShelfModel.Sample) → Fin (q2 (q16.run (q35.run (q78.run i)))).radio.replicas → (Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i))))
        (q5 (q16.run (q35.run (q78.run i))))) → Bool) × Bool) (q80 : Rep q78.stage ω q79) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q16.run (q35.run (q78.run i))))
        (@Transfer.Prog.models_empty q78.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q35) q78) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q7 _ (fun i => q5 (q16.run (q35.run (q78.run i)))) q84
        (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q35) q78) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q82 _ (fun i => Rack.Pod (q2
        (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) (@Transfer.Prog.models_empty q78.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q82 _ (fun i => Rack.Pod (q2 (q16.run (q35.run
        (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) q87 q86 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@hearPod._proof_1 E p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q85 (@Rep.reidx _ _ _ p _
        (@Rep.reidx _ _ _ p q17 q18 q35) q78)) :); have q90 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q82 q82) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q82) q82) (hearPod p) (fun i => ⟨⟨PUnit.unit, Rack.Pod (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))⟩, Rack.Pod (q2 (q16.run
        (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))⟩) (fun i => DFunLike.coe Rack.hearPod (q17 (q35.run (q78.run i)))) q88 q89 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q133) _
        (@Transfer.Prog.models_push _ _ _ q81 _ ω _ q79 (@Transfer.Prog.models_push _ _ _ _ _ d _ _ q85 (@Rep.reidx _ _ _ d q36 q37 q78)) q80) :); have q135 := (@Transfer.Prog.models_push q78.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q82 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q82 q82) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q82) q82) (hearPod p)) (duo d ω) (fun i => ⟨⟨⟨PUnit.unit, Rack.Pod (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run
        (q78.run i))))⟩, Rack.Pod (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))⟩, DFunLike.coe Rack.hearPod (q17 (q35.run (q78.run i)))⟩) (fun i => (q36 (q78.run i), q79 i)) q90 q134 :);
        have q180 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin replicas) _ (fun i => Fin (q2 (q16.run (q35.run (q78.run i)))).radio.replicas) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q84))) :); have q181 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q67 _ (fun i => Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i)))))) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q85))) :); have q182 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ XTR.Bit _ (fun i => Bool) q181 (@Transfer.tr_std q78.stage Type Bool) :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q71 _
        (fun i => Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool) (@Transfer.Prog.models_empty q78.stage) q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ XTR.Bit _ (fun i => Bool) q184 (@Transfer.tr_std q78.stage Type Bool) :); have q186 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q75 _
        (fun i => (Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool) × Bool) q180 q186 :); have q188 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q187 :);
        have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q81 _ (fun i => Fin (q2 (q16.run (q35.run (q78.run i)))).radio.replicas → (Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run
        (q78.run i))))) → Bool) × Bool) (@Transfer.Prog.models_empty q78.stage) q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q81 _ (fun i => Fin (q2 (q16.run (q35.run (q78.run i)))).radio.replicas → (Fin
        (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool) × Bool) q189 q188 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ replicas _ (fun i => (q2 (q16.run
        (q35.run (q78.run i)))).radio.replicas) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q84) :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q63) _ q85 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (wordLength E) _ (fun i => Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i)))))
        (@Transfer.Prog.models_empty q78.stage) q194 :); have q196 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q67 _ (fun i => Fin (Rack.Radio.wordLength
        (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i)))))) q193 q196 :); have q207 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q206) _ q84 :); have q208 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q191 _ (fun i => Rack.Radio.Feedstock (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :);
        have q209 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (Blob E) _ (fun i => Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool) q208 q183 :);
        have q210 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ aepBatch _ (fun i => (q2 (q16.run (q35.run (q78.run i)))).radio.aepBatch) q209 q207 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q238) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q85 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q17 q18 q35) q78)) :); have q240 := (@Transfer.Prog.models_push q78.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm q191) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q191) (Blob E)) aepBatch) (feed p) (fun i => ⟨⟨⟨PUnit.unit, Rack.Radio.Feedstock (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run
        (q78.run i))))⟩, Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool⟩, (q2 (q16.run (q35.run (q78.run i)))).radio.aepBatch⟩) (fun i => DFunLike.coe (Rack.Radio.feed (q2
        (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) (q17 (q35.run (q78.run i)))) q210 q239 :); have q241 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ =>
        (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm q71) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty replicas) q67) q192 (fun i => ⟨⟨PUnit.unit, (q2 (q16.run
        (q35.run (q78.run i)))).radio.replicas⟩, Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i)))))⟩) (fun i => DFunLike.coe (XTR.AEP.act (Rack.Radio.Feedstock (q2 (q16.run (q35.run
        (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) (Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool) (q2 (q16.run (q35.run (q78.run i)))).radio.aepBatch) (DFunLike.coe
        (Rack.Radio.feed (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) (q17 (q35.run (q78.run i))))) q197 (Transfer.Prog.rep_read _ _ _ _ _ q198 _ q240) :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _
        (@XTR.relay._proof_1 q67 replicas q192) _ q241 :); have q243 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q81 q81) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty q81) q81) (hear p) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q16.run (q35.run (q78.run i)))).radio.replicas → (Fin (Rack.Radio.wordLength (q2 (q16.run
        (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool) × Bool⟩, Fin (q2 (q16.run (q35.run (q78.run i)))).radio.replicas → (Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run
        (q78.run i))))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (q2 (q16.run (q35.run (q78.run i)))).radio.replicas)) (Equiv.prodCongr (DFunLike.coe (XTR.AEP.act (Rack.Radio.Feedstock (q2 (q16.run (q35.run
        (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) (Fin (Rack.Radio.wordLength (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool) (q2 (q16.run (q35.run (q78.run i)))).radio.aepBatch) (DFunLike.coe
        (Rack.Radio.feed (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) (q17 (q35.run (q78.run i))))) (Equiv.refl Bool))) q190 q242 :); have q244 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q81 _ ω _ q79 q243 q80 :); have q245 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q81 q81 (hear p) ω) _ q244 :); have q246 := (Transfer.Prog.models_push _ ((fun ρ => Fin
        (Nat.cast 2 ^ ρ.1.2.radio.dirty) : ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E → Type)) :) Dirt _ d _ (fun i => q36 (q78.run i)) q85 (@Rep.reidx _ _ _ d q36 q37 q78) :); have q247 := (@Transfer.Prog.models_push q78.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (Nat.cast 2 ^ ρ.1.2.radio.dirty) :) (fun ρ => Fin ρ.1.1.2.radio.replicas → (Fin (Rack.Radio.wordLength ρ.1.1.2 ρ.1.2) → Bool) × Bool) q81 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (Nat.cast 2 ^ ρ.1.2.radio.dirty)) Dirt (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Rack) q4 Transfer.Prog.empty rack) q7) d :) q166 (fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run (q35.run (q78.run i)))⟩, q5 (q16.run (q35.run (q78.run i)))⟩, q36 (q78.run i)⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q2
        (q16.run (q35.run (q78.run i)))).radio.replicas)) (Equiv.prodCongr (DFunLike.coe (XTR.AEP.act (Rack.Radio.Feedstock (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) (Fin (Rack.Radio.wordLength (q2 (q16.run
        (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i))))) → Bool) (q2 (q16.run (q35.run (q78.run i)))).radio.aepBatch) (DFunLike.coe (Rack.Radio.feed (q2 (q16.run (q35.run (q78.run i)))) (q5 (q16.run (q35.run (q78.run i)))))
        (q17 (q35.run (q78.run i))))) (Equiv.refl Bool))) (q79 i)) q246 q245 :); have q248 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q179) _ q247 :); have q249 := (Transfer.tr_eq _ _ (HEquiv.eval (hearPod p) (duo d ω))
        (duo d q166) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q135) q248 :); have q252 := (fun (q250 : ShelfModel.Sample) => q0 (q2 (q16.run (q35.run (q78.run q250)))) (q5 (q16.run (q35.run (q78.run q250)))) (q17 (q35.run
        (q78.run q250))) (q36 (q78.run q250)) (q79 q250) :); (Transfer.doneBase q78.stage _ (Transfer.finish _ _ q249 q252) :) :); (Transfer.discharge _ _ q81 _ _ q77 q254 :) :); (Transfer.discharge _ _ Dirt _ _ q34 q255 :) :);
        (Transfer.discharge _ _ (HPerm q9) _ _ q15 q256 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q257 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q259 :)
      exact Transfer.doneClose _ _ q261); clear p d ω; intro capture capture p d ω); rfl

end Radio

end OAI.NumberTheory.RankCircuits.Igneous
