-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Igneous.Giant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

/-- Auxiliary size parameters for actor page. -/
structure RadioCfg where
  echoes : ℕ
  flips : ℕ
  slips : ℕ
  rooms : ℕ
  aepBatch : ℕ
  replicas : ℕ
  dirty : ℕ

def radioCfg : Hy RadioCfg :=
  Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fun ρ =>
    { echoes := (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2), flips := (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2), slips := (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2), rooms := (delta% (delta% (delta% (delta% ρ.1).1).1).2), aepBatch := (delta% (delta% (delta% ρ.1).1).2), replicas := (delta% (delta% ρ.1).2), dirty := (delta% ρ.2) })
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 890)) (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000))
    (SlackN 690000000)) (QN 50000)) (fixed RadioCfg) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 890) q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 890) _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 975) q4) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 975) _ q4 q16 q5 :); have q32 := (fun
         (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (QN 1100000) q6) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 1100000) _ q6 q17 q7 :); have q30 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 (QN 995) q8) =>
         have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 995) _ q8 q18 q9 :); have q28 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q1 (QN 1400000) q10) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ (QN 1400000) _ q10 q19 q11 :); have q26 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q1 (SlackN 690000000) q12) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (SlackN 690000000) _ q12 q20 q13 :); have q24 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 (QN 50000) q14) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 50000) _ q14 q21 q15 :);
         have q23 := (Transfer.Prog.fits _ (fun ρ => RadioCfg) (fun ρ => { echoes := ρ.1.1.1.1.1.1.2, flips := ρ.1.1.1.1.1.2, slips := ρ.1.1.1.1.2, rooms := ρ.1.1.1.2, aepBatch := ρ.1.1.2, replicas := ρ.1.2, dirty := ρ.2 }) _
         (fixed RadioCfg) _ q22 (@Transfer.tr_std q1 Type RadioCfg) :); (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
       exact Transfer.doneClose _ _ q38))

/-- Slot dimensions in standard combinatorial terms. -/
structure Rack where
  levels : ℕ
  copies : ℕ
  markers : ℕ
  breadth : ℕ
  width : ℕ
  /-- Cold-group channel width for Deck. -/
  batch : ℕ
  radio : RadioCfg

namespace Rack
variable (r : Rack)

/-- Deck level, counted from 0 (coarser grid as level increases). -/
abbrev Level := Fin r.levels
abbrev Copy := Fin r.copies
/-- Orientation bit true for horizontal (over-resolved). -/
abbrev Row := r.Level × Bool × r.Copy

/-- Markers, i.e. principal columns (coordinates in the marker grid);
also indexes physical directions. -/
abbrev Marker := Fin r.markers

/-- Bit temperatures indexed by an integer τ; here τ+1. -/
def slots := 2*r.width + 2
abbrev BitSlot := Fin r.slots
abbrev Mask := Fin r.breadth

/-- Auxiliary columns, an independent radix symbol ("bit") each.
A stack of independent symbol pairs per mask index; most only needed
at the cold end. -/
abbrev Bit := r.BitSlot × r.Mask × Fin r.batch × Bool

abbrev Col := r.Marker ⊕ r.Bit
abbrev Axis := r.Row × r.Col
end Rack

/-- Fixed slot dimensions. One shadow parameter for the whole rack. -/
def rack : Hy Rack :=
  Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
    { levels := (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2), copies := (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2), markers := (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2), breadth := (delta% (delta% (delta% (delta% ρ.1).1).1).2), width := (delta% (delta% (delta% ρ.1).1).2), batch := (delta% (delta% ρ.1).2), radio := (delta% ρ.2) })
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
    (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 200)) (QN 450)) (powerN 500 1000)) (powerN 500 5)) (powerN 0 1024))
    (QN 500)) radioCfg) (fixed Rack) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 200) q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 200) _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 450) q4) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 450) _ q4 q16 q5 :); have q32 := (fun
         (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (powerN 500 1000) q6) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (powerN 500 1000) _ q6 q17 q7 :); have q30 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1
         (powerN 500 5) q8) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (powerN 500 5) _ q8 q18 q9 :); have q28 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q1 (powerN 0 1024) q10) =>
         have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (powerN 0 1024) _ q10 q19 q11 :); have q26 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q1 (QN 500) q12) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ (QN 500) _ q12 q20 q13 :); have q24 := (fun (q14 : ShelfModel.Sample → RadioCfg) (q15 : Rep q1 radioCfg q14) => have q22 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ radioCfg _ q14 q21 q15 :);
         have q23 := (Transfer.Prog.fits _ (fun ρ => Rack) (fun ρ => { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) _ (fixed Rack) _ q22
         (@Transfer.tr_std q1 Type Rack) :); (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type RadioCfg) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
       exact Transfer.doneClose _ _ q38))

def levelCount : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).levels) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.levels) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                            exact Transfer.doneClose _ _ q8))
def copyCount : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).copies) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.copies) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                           exact Transfer.doneClose _ _ q8))
def markerCount : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).markers) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.markers) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                             exact Transfer.doneClose _ _ q8))
def maskCount : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).breadth) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.breadth) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                           exact Transfer.doneClose _ _ q8))
def widthCount : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).width) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.width) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                            exact Transfer.doneClose _ _ q8))
def batchCount : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).batch) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.batch) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                            exact Transfer.doneClose _ _ q8))
def slotCount : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => ℕ) (fun ρ => Rack.slots (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (fixed ℕ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.slots ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                           exact Transfer.doneClose _ _ q8))

theorem levelCount_eq : levelCount = JN := by
  unfold levelCount rack; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 : ℕ)
                             (capture_6 : RadioCfg), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := capture_6 : Rack }.levels = capture from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := QN 200
                              let q7 := QN 450
                              let q10 := powerN 500 1000
                              let q13 := powerN 500 5
                              let q16 := powerN 0 1024
                              let q19 := QN 500
                              let q25 := fixed Rack
                              have q30 := fun (q22 : ShelfModel.Stage) => have q28 := (fun (q23 : ShelfModel.Sample → Rack) (q24 : Rep q22 rack q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ rack _ q23
                                (@Transfer.Prog.models_empty q22) q24 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.levels) _ (fixed ℕ) _ q26 (@Transfer.tr_std q22 Type ℕ) :); (Transfer.doneBase q22 _ q27 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Rack) q28 :)
                              have q68 := fun (q31 : ShelfModel.Stage) => have q66 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 q4 q32) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q32
                                (@Transfer.Prog.models_empty q31) q33 :); have q64 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31 q7 q34) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q34 q46 q35 :);
                                have q62 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 q10 q36) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q36 q47 q37 :); have q60 := (fun (q38 : ShelfModel.Sample → ℕ)
                                (q39 : Rep q31 q13 q38) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q38 q48 q39 :); have q58 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q31 q16 q40) =>
                                have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q40 q49 q41 :); have q56 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q31 q19 q42) => have q51 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ q19 _ q42 q50 q43 :); have q54 := (fun (q44 : ShelfModel.Sample → RadioCfg) (q45 : Rep q31 radioCfg q44) => have q52 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                                (fixed RadioCfg) _ radioCfg _ q44 q51 q45 :); have q53 := (Transfer.Prog.fits _ (fun ρ => Rack) (fun ρ =>
                                { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) _ q25 _ q52 (@Transfer.tr_std q31 Type Rack) :);
                                (Transfer.doneBase q31 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type RadioCfg) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q56 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q31 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q66 :)
                              let q77 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q7) q10) q13) q16) q19) radioCfg
                              have q78 := Transfer.doneClose _ _ q68
                              let q79 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q77 q25 q78
                              have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q96 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 q69 q6 :);
                                have q94 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q70 q9 :); have q92 := (fun (q11 : ShelfModel.Sample → ℕ)
                                (q12 : Rep q1 q13 q11) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q71 q12 :); have q90 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 q16 q14) =>
                                have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q14 q72 q15 :); have q88 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q1 q19 q17) => have q74 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ q19 _ q17 q73 q18 :); have q86 := (fun (q20 : ShelfModel.Sample → RadioCfg) (q21 : Rep q1 radioCfg q20) => have q75 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                                (fixed RadioCfg) _ radioCfg _ q20 q74 q21 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ q79 _
                                (fun i => { levels := q2 i, copies := q5 i, markers := q8 i, breadth := q11 i, width := q14 i, batch := q17 i, radio := q20 i }) (@Transfer.Prog.models_empty q1) q76 :);
                                have q81 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q25 Transfer.Prog.empty q79) _ (Transfer.doneClose _ _ q30) _ q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => q0
                                (q2 q82) (q5 q82) (q8 q82) (q11 q82) (q14 q82) (q17 q82) (q20 q82) :); have q85 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q81 q3) q84 :); (Transfer.doneBase q1 _ q85 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type RadioCfg) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q1 Type ℕ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q98 :)
                              exact Transfer.doneClose _ _ q100); intro capture capture capture capture capture capture capture); rfl
theorem copyCount_eq : copyCount = copiesN := by
  unfold copyCount rack; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 : ℕ)
                            (capture_6 : RadioCfg), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := capture_6 : Rack }.copies = capture_1 from (by
                             set_option backward.isDefEq.respectTransparency false in
                             let q4 := QN 200
                             let q7 := QN 450
                             let q10 := powerN 500 1000
                             let q13 := powerN 500 5
                             let q16 := powerN 0 1024
                             let q19 := QN 500
                             let q25 := fixed Rack
                             have q30 := fun (q22 : ShelfModel.Stage) => have q28 := (fun (q23 : ShelfModel.Sample → Rack) (q24 : Rep q22 rack q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ rack _ q23
                               (@Transfer.Prog.models_empty q22) q24 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.copies) _ (fixed ℕ) _ q26 (@Transfer.tr_std q22 Type ℕ) :); (Transfer.doneBase q22 _ q27 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Rack) q28 :)
                             have q68 := fun (q31 : ShelfModel.Stage) => have q66 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 q4 q32) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q32
                               (@Transfer.Prog.models_empty q31) q33 :); have q64 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31 q7 q34) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q34 q46 q35 :);
                               have q62 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 q10 q36) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q36 q47 q37 :); have q60 := (fun (q38 : ShelfModel.Sample → ℕ)
                               (q39 : Rep q31 q13 q38) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q38 q48 q39 :); have q58 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q31 q16 q40) =>
                               have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q40 q49 q41 :); have q56 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q31 q19 q42) => have q51 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (fixed ℕ) _ q19 _ q42 q50 q43 :); have q54 := (fun (q44 : ShelfModel.Sample → RadioCfg) (q45 : Rep q31 radioCfg q44) => have q52 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                               (fixed RadioCfg) _ radioCfg _ q44 q51 q45 :); have q53 := (Transfer.Prog.fits _ (fun ρ => Rack) (fun ρ =>
                               { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) _ q25 _ q52 (@Transfer.tr_std q31 Type Rack) :);
                               (Transfer.doneBase q31 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type RadioCfg) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q56 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q31 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q66 :)
                             let q77 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                               ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                               ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                               (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q7) q10) q13) q16) q19) radioCfg
                             have q78 := Transfer.doneClose _ _ q68
                             let q79 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                               { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q77 q25 q78
                             have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q96 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 q69 q6 :);
                               have q94 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q70 q9 :); have q92 := (fun (q11 : ShelfModel.Sample → ℕ)
                               (q12 : Rep q1 q13 q11) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q71 q12 :); have q90 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 q16 q14) =>
                               have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q14 q72 q15 :); have q88 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q1 q19 q17) => have q74 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (fixed ℕ) _ q19 _ q17 q73 q18 :); have q86 := (fun (q20 : ShelfModel.Sample → RadioCfg) (q21 : Rep q1 radioCfg q20) => have q75 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                               (fixed RadioCfg) _ radioCfg _ q20 q74 q21 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ q79 _ (fun i =>
                               { levels := q2 i, copies := q5 i, markers := q8 i, breadth := q11 i, width := q14 i, batch := q17 i, radio := q20 i }) (@Transfer.Prog.models_empty q1) q76 :); have q81 := (Transfer.Prog.rep_read _ _ _
                               (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q25 Transfer.Prog.empty q79) _ (Transfer.doneClose _ _ q30) _ q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => q0 (q2 q82) (q5 q82) (q8 q82) (q11 q82)
                               (q14 q82) (q17 q82) (q20 q82) :); have q85 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q81 q6) q84 :); (Transfer.doneBase q1 _ q85 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q1 Type RadioCfg) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q90 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q1 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q98 :)
                             exact Transfer.doneClose _ _ q100); intro capture capture capture capture capture capture capture); rfl
theorem markerCount_eq : markerCount = mN := by
  unfold markerCount rack; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 : ℕ)
                              (capture_6 : RadioCfg), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := capture_6 : Rack }.markers = capture_2 from (by
                               set_option backward.isDefEq.respectTransparency false in
                               let q4 := QN 200
                               let q7 := QN 450
                               let q10 := powerN 500 1000
                               let q13 := powerN 500 5
                               let q16 := powerN 0 1024
                               let q19 := QN 500
                               let q25 := fixed Rack
                               have q30 := fun (q22 : ShelfModel.Stage) => have q28 := (fun (q23 : ShelfModel.Sample → Rack) (q24 : Rep q22 rack q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ rack _ q23
                                 (@Transfer.Prog.models_empty q22) q24 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.markers) _ (fixed ℕ) _ q26 (@Transfer.tr_std q22 Type ℕ) :); (Transfer.doneBase q22 _ q27 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Rack) q28 :)
                               have q68 := fun (q31 : ShelfModel.Stage) => have q66 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 q4 q32) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q32
                                 (@Transfer.Prog.models_empty q31) q33 :); have q64 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31 q7 q34) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q34 q46 q35 :);
                                 have q62 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 q10 q36) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q36 q47 q37 :); have q60 := (fun
                                 (q38 : ShelfModel.Sample → ℕ) (q39 : Rep q31 q13 q38) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q38 q48 q39 :); have q58 := (fun (q40 : ShelfModel.Sample → ℕ)
                                 (q41 : Rep q31 q16 q40) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q40 q49 q41 :); have q56 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q31 q19 q42) =>
                                 have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ q42 q50 q43 :); have q54 := (fun (q44 : ShelfModel.Sample → RadioCfg) (q45 : Rep q31 radioCfg q44) =>
                                 have q52 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg) (fixed RadioCfg) _ radioCfg _ q44 q51 q45 :); have q53 := (Transfer.Prog.fits _ (fun ρ => Rack) (fun ρ =>
                                 { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) _ q25 _ q52 (@Transfer.tr_std q31 Type Rack) :);
                                 (Transfer.doneBase q31 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type RadioCfg) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q56 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                 (@Transfer.tr_std q31 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q66 :)
                               let q77 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                 ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                 ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q7) q10) q13) q16) q19) radioCfg
                               have q78 := Transfer.doneClose _ _ q68
                               let q79 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                 { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q77 q25 q78
                               have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q96 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 q69 q6 :);
                                 have q94 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q70 q9 :); have q92 := (fun (q11 : ShelfModel.Sample → ℕ)
                                 (q12 : Rep q1 q13 q11) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q71 q12 :); have q90 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 q16 q14) =>
                                 have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q14 q72 q15 :); have q88 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q1 q19 q17) => have q74 := (Transfer.Prog.models_push _
                                 (fun ρ => ℕ) (fixed ℕ) _ q19 _ q17 q73 q18 :); have q86 := (fun (q20 : ShelfModel.Sample → RadioCfg) (q21 : Rep q1 radioCfg q20) => have q75 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                                 (fixed RadioCfg) _ radioCfg _ q20 q74 q21 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ q79 _
                                 (fun i => { levels := q2 i, copies := q5 i, markers := q8 i, breadth := q11 i, width := q14 i, batch := q17 i, radio := q20 i }) (@Transfer.Prog.models_empty q1) q76 :);
                                 have q81 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q25 Transfer.Prog.empty q79) _ (Transfer.doneClose _ _ q30) _ q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => q0
                                 (q2 q82) (q5 q82) (q8 q82) (q11 q82) (q14 q82) (q17 q82) (q20 q82) :); have q85 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q81 q9) q84 :); (Transfer.doneBase q1 _ q85 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type RadioCfg) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                 (@Transfer.tr_std q1 Type ℕ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q98 :)
                               exact Transfer.doneClose _ _ q100); intro capture capture capture capture capture capture capture); rfl
theorem maskCount_eq : maskCount = breadthN := by
  unfold maskCount rack; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 : ℕ)
                            (capture_6 : RadioCfg), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := capture_6 : Rack }.breadth = capture_3 from (by
                             set_option backward.isDefEq.respectTransparency false in
                             let q4 := QN 200
                             let q7 := QN 450
                             let q10 := powerN 500 1000
                             let q13 := powerN 500 5
                             let q16 := powerN 0 1024
                             let q19 := QN 500
                             let q25 := fixed Rack
                             have q30 := fun (q22 : ShelfModel.Stage) => have q28 := (fun (q23 : ShelfModel.Sample → Rack) (q24 : Rep q22 rack q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ rack _ q23
                               (@Transfer.Prog.models_empty q22) q24 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.breadth) _ (fixed ℕ) _ q26 (@Transfer.tr_std q22 Type ℕ) :); (Transfer.doneBase q22 _ q27 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Rack) q28 :)
                             have q68 := fun (q31 : ShelfModel.Stage) => have q66 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 q4 q32) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q32
                               (@Transfer.Prog.models_empty q31) q33 :); have q64 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31 q7 q34) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q34 q46 q35 :);
                               have q62 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 q10 q36) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q36 q47 q37 :); have q60 := (fun (q38 : ShelfModel.Sample → ℕ)
                               (q39 : Rep q31 q13 q38) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q38 q48 q39 :); have q58 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q31 q16 q40) =>
                               have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q40 q49 q41 :); have q56 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q31 q19 q42) => have q51 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (fixed ℕ) _ q19 _ q42 q50 q43 :); have q54 := (fun (q44 : ShelfModel.Sample → RadioCfg) (q45 : Rep q31 radioCfg q44) => have q52 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                               (fixed RadioCfg) _ radioCfg _ q44 q51 q45 :); have q53 := (Transfer.Prog.fits _ (fun ρ => Rack) (fun ρ =>
                               { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) _ q25 _ q52 (@Transfer.tr_std q31 Type Rack) :);
                               (Transfer.doneBase q31 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type RadioCfg) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q56 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q31 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q66 :)
                             let q77 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                               ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                               ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                               (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q7) q10) q13) q16) q19) radioCfg
                             have q78 := Transfer.doneClose _ _ q68
                             let q79 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                               { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q77 q25 q78
                             have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q96 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 q69 q6 :);
                               have q94 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q70 q9 :); have q92 := (fun (q11 : ShelfModel.Sample → ℕ)
                               (q12 : Rep q1 q13 q11) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q71 q12 :); have q90 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 q16 q14) =>
                               have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q14 q72 q15 :); have q88 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q1 q19 q17) => have q74 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (fixed ℕ) _ q19 _ q17 q73 q18 :); have q86 := (fun (q20 : ShelfModel.Sample → RadioCfg) (q21 : Rep q1 radioCfg q20) => have q75 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                               (fixed RadioCfg) _ radioCfg _ q20 q74 q21 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ q79 _ (fun i =>
                               { levels := q2 i, copies := q5 i, markers := q8 i, breadth := q11 i, width := q14 i, batch := q17 i, radio := q20 i }) (@Transfer.Prog.models_empty q1) q76 :); have q81 := (Transfer.Prog.rep_read _ _ _
                               (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q25 Transfer.Prog.empty q79) _ (Transfer.doneClose _ _ q30) _ q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => q0 (q2 q82) (q5 q82) (q8 q82) (q11 q82)
                               (q14 q82) (q17 q82) (q20 q82) :); have q85 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q81 q12) q84 :); (Transfer.doneBase q1 _ q85 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q1 Type RadioCfg) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q90 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q1 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q98 :)
                             exact Transfer.doneClose _ _ q100); intro capture capture capture capture capture capture capture); rfl
theorem widthCount_eq : widthCount = WN := by
  unfold widthCount rack; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 : ℕ)
                             (capture_6 : RadioCfg), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := capture_6 : Rack }.width = capture_4 from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := QN 200
                              let q7 := QN 450
                              let q10 := powerN 500 1000
                              let q13 := powerN 500 5
                              let q16 := powerN 0 1024
                              let q19 := QN 500
                              let q25 := fixed Rack
                              have q30 := fun (q22 : ShelfModel.Stage) => have q28 := (fun (q23 : ShelfModel.Sample → Rack) (q24 : Rep q22 rack q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ rack _ q23
                                (@Transfer.Prog.models_empty q22) q24 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.width) _ (fixed ℕ) _ q26 (@Transfer.tr_std q22 Type ℕ) :); (Transfer.doneBase q22 _ q27 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Rack) q28 :)
                              have q68 := fun (q31 : ShelfModel.Stage) => have q66 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 q4 q32) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q32
                                (@Transfer.Prog.models_empty q31) q33 :); have q64 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31 q7 q34) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q34 q46 q35 :);
                                have q62 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 q10 q36) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q36 q47 q37 :); have q60 := (fun (q38 : ShelfModel.Sample → ℕ)
                                (q39 : Rep q31 q13 q38) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q38 q48 q39 :); have q58 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q31 q16 q40) =>
                                have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q40 q49 q41 :); have q56 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q31 q19 q42) => have q51 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ q19 _ q42 q50 q43 :); have q54 := (fun (q44 : ShelfModel.Sample → RadioCfg) (q45 : Rep q31 radioCfg q44) => have q52 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                                (fixed RadioCfg) _ radioCfg _ q44 q51 q45 :); have q53 := (Transfer.Prog.fits _ (fun ρ => Rack) (fun ρ =>
                                { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) _ q25 _ q52 (@Transfer.tr_std q31 Type Rack) :);
                                (Transfer.doneBase q31 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type RadioCfg) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q56 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q31 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q66 :)
                              let q77 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q7) q10) q13) q16) q19) radioCfg
                              have q78 := Transfer.doneClose _ _ q68
                              let q79 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q77 q25 q78
                              have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q96 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 q69 q6 :);
                                have q94 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q70 q9 :); have q92 := (fun (q11 : ShelfModel.Sample → ℕ)
                                (q12 : Rep q1 q13 q11) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q71 q12 :); have q90 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 q16 q14) =>
                                have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q14 q72 q15 :); have q88 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q1 q19 q17) => have q74 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ q19 _ q17 q73 q18 :); have q86 := (fun (q20 : ShelfModel.Sample → RadioCfg) (q21 : Rep q1 radioCfg q20) => have q75 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                                (fixed RadioCfg) _ radioCfg _ q20 q74 q21 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ q79 _
                                (fun i => { levels := q2 i, copies := q5 i, markers := q8 i, breadth := q11 i, width := q14 i, batch := q17 i, radio := q20 i }) (@Transfer.Prog.models_empty q1) q76 :);
                                have q81 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q25 Transfer.Prog.empty q79) _ (Transfer.doneClose _ _ q30) _ q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => q0
                                (q2 q82) (q5 q82) (q8 q82) (q11 q82) (q14 q82) (q17 q82) (q20 q82) :); have q85 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q81 q15) q84 :); (Transfer.doneBase q1 _ q85 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type RadioCfg) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q1 Type ℕ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q98 :)
                              exact Transfer.doneClose _ _ q100); intro capture capture capture capture capture capture capture); rfl
theorem batchCount_eq : batchCount = QN 500 := by
  unfold batchCount rack; (suffices q0 : ∀ (capture capture_1 capture_2 capture_3 capture_4 capture_5 : ℕ)
                             (capture_6 : RadioCfg), { levels := capture, copies := capture_1, markers := capture_2, breadth := capture_3, width := capture_4, batch := capture_5, radio := capture_6 : Rack }.batch = capture_5 from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := QN 200
                              let q7 := QN 450
                              let q10 := powerN 500 1000
                              let q13 := powerN 500 5
                              let q16 := powerN 0 1024
                              let q19 := QN 500
                              let q25 := fixed Rack
                              have q30 := fun (q22 : ShelfModel.Stage) => have q28 := (fun (q23 : ShelfModel.Sample → Rack) (q24 : Rep q22 rack q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ rack _ q23
                                (@Transfer.Prog.models_empty q22) q24 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.batch) _ (fixed ℕ) _ q26 (@Transfer.tr_std q22 Type ℕ) :); (Transfer.doneBase q22 _ q27 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Rack) q28 :)
                              have q68 := fun (q31 : ShelfModel.Stage) => have q66 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 q4 q32) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q32
                                (@Transfer.Prog.models_empty q31) q33 :); have q64 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31 q7 q34) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q34 q46 q35 :);
                                have q62 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 q10 q36) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q36 q47 q37 :); have q60 := (fun (q38 : ShelfModel.Sample → ℕ)
                                (q39 : Rep q31 q13 q38) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q38 q48 q39 :); have q58 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q31 q16 q40) =>
                                have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q40 q49 q41 :); have q56 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q31 q19 q42) => have q51 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ q19 _ q42 q50 q43 :); have q54 := (fun (q44 : ShelfModel.Sample → RadioCfg) (q45 : Rep q31 radioCfg q44) => have q52 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                                (fixed RadioCfg) _ radioCfg _ q44 q51 q45 :); have q53 := (Transfer.Prog.fits _ (fun ρ => Rack) (fun ρ =>
                                { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) _ q25 _ q52 (@Transfer.tr_std q31 Type Rack) :);
                                (Transfer.doneBase q31 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type RadioCfg) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q56 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q31 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q66 :)
                              let q77 := Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => RadioCfg) (fixed RadioCfg) (Transfer.Prog.push
                                ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q7) q10) q13) q16) q19) radioCfg
                              have q78 := Transfer.doneClose _ _ q68
                              let q79 := Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × RadioCfg) (fun ρ => Rack) (fun ρ =>
                                { levels := ρ.1.1.1.1.1.1.2, copies := ρ.1.1.1.1.1.2, markers := ρ.1.1.1.1.2, breadth := ρ.1.1.1.2, width := ρ.1.1.2, batch := ρ.1.2, radio := ρ.2 }) q77 q25 q78
                              have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q96 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 q69 q6 :);
                                have q94 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q10 q8) => have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ q8 q70 q9 :); have q92 := (fun (q11 : ShelfModel.Sample → ℕ)
                                (q12 : Rep q1 q13 q11) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q11 q71 q12 :); have q90 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q1 q16 q14) =>
                                have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q14 q72 q15 :); have q88 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q1 q19 q17) => have q74 := (Transfer.Prog.models_push _
                                (fun ρ => ℕ) (fixed ℕ) _ q19 _ q17 q73 q18 :); have q86 := (fun (q20 : ShelfModel.Sample → RadioCfg) (q21 : Rep q1 radioCfg q20) => have q75 := (Transfer.Prog.models_push _ (fun ρ => RadioCfg)
                                (fixed RadioCfg) _ radioCfg _ q20 q74 q21 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Rack) q25 _ q79 _
                                (fun i => { levels := q2 i, copies := q5 i, markers := q8 i, breadth := q11 i, width := q14 i, batch := q17 i, radio := q20 i }) (@Transfer.Prog.models_empty q1) q76 :);
                                have q81 := (Transfer.Prog.rep_read _ _ _ (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q25 Transfer.Prog.empty q79) _ (Transfer.doneClose _ _ q30) _ q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => q0
                                (q2 q82) (q5 q82) (q8 q82) (q11 q82) (q14 q82) (q17 q82) (q20 q82) :); have q85 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q81 q18) q84 :); (Transfer.doneBase q1 _ q85 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type RadioCfg) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q1 Type ℕ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q98 :)
                              exact Transfer.doneClose _ _ q100); intro capture capture capture capture capture capture capture); rfl

theorem slotCount_eq : slotCount = 2 * widthCount + 2 := by (suffices q0 : ∀ (capture : Rack), Rack.slots capture = Nat.cast (nat_lit 2) * capture.width + Nat.cast (nat_lit 2) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Rack) (q6 : Rep q4 rack q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                  (fixed Rack) _ rack _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.slots ρ.2) _ (fixed ℕ) _ q7
                                                                  (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Rack) q9 :)
                                                                have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                have q15 := @instAddHy._proof_1 ℕ instAddNat (2 * widthCount) 2
                                                                have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Rack) (q19 : Rep q17 rack q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Rack) (fixed Rack) _ rack _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.width) _ (fixed ℕ) _ q20
                                                                  (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Rack) q22 :)
                                                                have q35 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1)
                                                                  (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q33 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                  (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :);
                                                                  have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ widthCount _ (fun i =>
                                                                  (q2 i).width) q16 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 widthCount) _ q26 :); have q28 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ℕ) (fixed ℕ) _ (2 * widthCount) _ (fun i => Nat.cast 2 * (q2 i).width) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q28 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q30 := (Transfer.tr_eq _ _ slotCount _ _ _ q13
                                                                  (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q29) :); have q32 := (Transfer.finish _ _ q30 (fun (q31 : ShelfModel.Sample) => q0 (q2 q31)) :); (Transfer.doneBase q1 _ q32 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q33 :)
                                                                exact Transfer.doneClose _ _ q35); intro capture); rfl

theorem levelCount_cast :
    (levelCount : ℝˢ) = J := by rw [levelCount_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     have q3 := Tropic.Op.eqSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast JN) (Q 200)
                                                     have q4 := @Iff.mpr _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } false false
                                                       (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } (hnatCast JN) (Q 200))) q3 (@Iff.mp _ _ q3 (@QN_cast _))
                                                     exact Classical.byContradiction (fun (q1 : ¬hnatCast JN = J) => q1 q4))
theorem copyCount_cast :
    (copyCount : ℝˢ) = copies := by rw [copyCount_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        have q3 := Tropic.Op.eqSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast copiesN) (Q 450)
                                                        have q4 := @Iff.mpr _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } false false
                                                          (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } (hnatCast copiesN) (Q 450))) q3 (@Iff.mp _ _ q3 (@QN_cast _))
                                                        exact Classical.byContradiction (fun (q1 : ¬hnatCast copiesN = copies) => q1 q4))
theorem markerCount_cast :
    (markerCount : ℝˢ) = m := by rw [markerCount_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       have q3 := Tropic.Op.eqSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast mN) (Q 500 ^ 1000)
                                                       have q4 := @Iff.mpr _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } false false
                                                         (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } (hnatCast mN) (Q 500 ^ 1000))) q3 (@Iff.mp _ _ q3 (@powerN_cast _ _))
                                                       exact Classical.byContradiction (fun (q1 : ¬hnatCast mN = m) => q1 q4))
theorem maskCount_cast :
    (maskCount : ℝˢ) = breadth := by rw [maskCount_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         have q3 := Tropic.Op.eqSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast breadthN) (Q 500 ^ 5)
                                                         have q4 := @Iff.mpr _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } false false
                                                           (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } (hnatCast breadthN) (Q 500 ^ 5))) q3 (@Iff.mp _ _ q3 (@powerN_cast _ _))
                                                         exact Classical.byContradiction (fun (q1 : ¬hnatCast breadthN = breadth) => q1 q4))
theorem widthCount_cast :
    (widthCount : ℝˢ) = W := by rw [widthCount_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     have q3 := Tropic.Op.eqSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast WN) (U ^ 1024)
                                                     have q4 := @Iff.mpr _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } false false
                                                       (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } (hnatCast WN) (U ^ 1024))) q3 (@Iff.mp _ _ q3 (@powerN_cast _ _))
                                                     exact Classical.byContradiction (fun (q1 : ¬hnatCast WN = W) => q1 q4))
theorem batchCount_cast :
    (batchCount : ℝˢ) = Q 500 := by rw [batchCount_eq]; (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := fun (q1 : ¬hnatCast (QN 500) = Q 500) => q1 (QN_cast 500)
                                                         exact Classical.byContradiction q2)

theorem slotCount_cast :
    (slotCount : ℝˢ) = 2 * W + 2 := by
  rw [← widthCount_cast, slotCount_eq]
  (suffices q0 : ∀ (capture : Rack), Nat.cast (Nat.cast (nat_lit 2) * capture.width + Nat.cast (nat_lit 2)) = HMul.hMul (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast capture.width) + Nat.cast (nat_lit 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q5 := 2 * widthCount
      let q6 := q5 + 2
      have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Rack) (q10 : Rep q8 rack q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q9
        (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.width) _ (fixed ℕ) _ q11 (@Transfer.tr_std q8 Type ℕ) :); (Transfer.doneBase q8 _ q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Rack) q13 :)
      let q25 : (Hy ℝ) := hnatCast widthCount
      have q38 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q36 := (fun (q2 : ShelfModel.Sample → Rack)
        (q3 : Rep q1 rack q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ widthCount _ (fun i => (q2 i).width) q7 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 widthCount) _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * (q2 i).width) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i =>
        Nat.cast 2) q20 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q5 2) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
        (fun i => Nat.cast 2 * (q2 i).width + Nat.cast 2) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q23 :); have q27 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ widthCount _ (fun i => (q2 i).width) (@Transfer.Prog.models_empty q1) q17 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast widthCount) _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q25 _ (fun i => Nat.cast (q2 i).width) q26 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q25) _ q29 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 * q25) _ (fun i => Nat.cast 2 * Nat.cast (q2 i).width) (@Transfer.Prog.models_empty q1) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q31 (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (2 * q25) 2) _ q32 :); have q35 := (Transfer.finish _ _
        (Transfer.tr_eq _ _ (hnatCast q6) _ _ _ q24 q33) (fun (q34 : ShelfModel.Sample) => q0 (q2 q34)) :); (Transfer.doneBase q1 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q36 :)
      exact Transfer.doneClose _ _ q38); intro capture); norm_cast

abbrev Level := HFin levelCount
abbrev Copy := HFin copyCount
abbrev Marker := HFin markerCount
abbrev Mask := HFin maskCount
abbrev Batch := HFin batchCount
abbrev BitSlot := HFin slotCount

abbrev Row := Level ×ᵢ fixed Bool ×ᵢ Copy
abbrev Bit := BitSlot ×ᵢ Mask ×ᵢ Batch ×ᵢ fixed Bool
def Col : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Rack) (fun ρ => Rack.Col (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack)
abbrev Axis := Row ×ᵢ Col

instance : HFinite Col := by (suffices q0 : ∀ (capture : Rack), Finite (Rack.Col capture) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _
                                   (fun i => Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :); have q9 := (Transfer.finish _ _ (Transfer.tr_fact
                                   (IsHFinite Col) _ q7) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q10 :)
                                 exact Transfer.doneClose _ _ q12); intro capture); infer_instance

def rowLevel (r : Row) : Level := ifst r
def rowBit (r : Row) : Hy Bool := ifst (isnd r)
def rowCopy (r : Row) : Copy := isnd (isnd r)
def bitSlot (b : Bit) : BitSlot := ifst b

def row (i : Level) (b : Hy Bool) (c : Copy) : Row := ipair i (ipair b c)

def markCol (k : Marker) : Col := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Rack) × Fin (delta% ρ.2).markers) (fun ρ => Rack.Marker (delta% (delta% ρ.1).2) ⊕ Rack.Bit (delta% (delta% ρ.1).2)) (fun ρ => Sum.inl (delta% ρ.2))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin (delta% ρ.2).markers) Marker (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) k) Col (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Rack) (q6 : Rep q4 rack q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q5
                                         (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.markers) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Rack) q9 :)
                                       have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                         (fixed ℕ) _ markerCount _ (fun i => (q2 i).markers) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q23 := (fun (q16 : Reidx q1)
                                         (q17 : (i : ShelfModel.Sample) → Fin (q2 (q16.run i)).markers) (q18 : Rep q16.stage k q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q16.run i))
                                         (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2.markers) Marker _ k _ q17 q19 q18 :);
                                         have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q19 :); have q22 := (@Transfer.Prog.fits q16.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin ρ.2.markers) (fun ρ =>
                                         Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin ρ.2.markers) Marker (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
                                         (fixed Rack) Transfer.Prog.empty rack) k) Col (fun i => ⟨⟨PUnit.unit, q2 (q16.run i)⟩, q17 i⟩) q20 q21 :); (Transfer.doneBase q16.stage _ q22 :) :); (Transfer.discharge _ _ Marker _ _ q15 q23 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q24 :)
                                       exact Transfer.doneClose _ _ q26))
def bitCol (b : Bit) : Col := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Rack) × Fin (Rack.slots (delta% ρ.2)) × Fin (delta% ρ.2).breadth × Fin (delta% ρ.2).batch × Bool) (fun ρ => Rack.Marker (delta% (delta% ρ.1).2) ⊕ Rack.Bit
  (delta% (delta% ρ.1).2)) (fun ρ => Sum.inr (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin (Rack.slots (delta% ρ.2)) × Fin (delta% ρ.2).breadth × Fin (delta% ρ.2).batch × Bool) Bit
  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) b) Col (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed Rack
                                   have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Rack) (q7 : Rep q5 rack q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q6
                                     (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.slots ρ.2) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Rack) q10 :)
                                   have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → Rack) (q20 : Rep q18 rack q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q19
                                     (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.breadth) _ (fixed ℕ) _ q21 (@Transfer.tr_std q18 Type ℕ) :); (Transfer.doneBase q18 _ q22 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Rack) q23 :)
                                   have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Rack) (q32 : Rep q30 rack q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q31
                                     (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.batch) _ (fixed ℕ) _ q33 (@Transfer.tr_std q30 Type ℕ) :); (Transfer.doneBase q30 _ q34 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Rack) q35 :)
                                   have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ slotCount _
                                     (fun i => Rack.slots (q2 i)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ BitSlot _ (fun i => Fin (Rack.slots (q2 i))) (@Transfer.Prog.models_empty q1) q16 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q13 :);
                                     have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ maskCount _ (fun i => (q2 i).breadth) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                     Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Mask _ (fun i => Fin (q2 i).breadth) (@Transfer.Prog.models_empty q1) q28 :);
                                     have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q13 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ batchCount _ (fun i => (q2 i).batch)
                                     (@Transfer.Prog.models_empty q1) q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ Batch _ (fun i => Fin (q2 i).batch) (@Transfer.Prog.models_empty q1) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                     (fixed Bool) _ (fun i => Bool) q41 (@Transfer.tr_std q1 Type Bool) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Type) (GermKit.U.standard Type) _ (ProdObj Batch (fixed Bool)) _ (fun i => Fin (q2 i).batch × Bool) q29 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :);
                                     have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Mask (ProdObj Batch (fixed Bool))) _ (fun i => Fin (q2 i).breadth × Fin (q2 i).batch × Bool) q17 q45 :);
                                     have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q55 := (fun (q48 : Reidx q1) (q49 : (i : ShelfModel.Sample) → Fin (Rack.slots (q2 (q48.run i))) × Fin (q2
                                     (q48.run i)).breadth × Fin (q2 (q48.run i)).batch × Bool) (q50 : Rep q48.stage b q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q48.run i))
                                     (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q3 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit _ b _ q49 q51 q50 :);
                                     have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q51 :); have q54 := (@Transfer.Prog.fits q48.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin
                                     (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) (fun ρ => Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin
                                     (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q4 Transfer.Prog.empty rack) b) Col (fun i => ⟨⟨PUnit.unit, q2
                                     (q48.run i)⟩, q49 i⟩) q52 q53 :); (Transfer.doneBase q48.stage _ q54 :) :); (Transfer.discharge _ _ Bit _ _ q47 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q56 :)
                                   exact Transfer.doneClose _ _ q58))

section
variable (i : Level) (b : Hy Bool) (c : Copy)

@[simp] theorem rowLevel_row : rowLevel (row i b c) = i := by (suffices q0 : ∀ (capture : Rack) (i : Fin capture.levels) (b : Bool) (c : Fin capture.copies), (i, b, c).1 = i from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Rack) (q6 : Rep q4 rack q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                    (fixed Rack) _ rack _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.levels) _ (fixed ℕ) _ q7
                                                                    (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Rack) q9 :)
                                                                  have q28 := fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → Rack) (q23 : Rep q21 rack q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Rack) (fixed Rack) _ rack _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.copies) _ (fixed ℕ) _ q24
                                                                    (@Transfer.tr_std q21 Type ℕ) :); (Transfer.doneBase q21 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Rack) q26 :)
                                                                  let q36 := ProdObj (fixed Bool) Copy
                                                                  let q50 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                    (GermKit.U.standard Type) Transfer.Prog.empty Level) q36
                                                                  have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                    (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :);
                                                                    have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q13 :);
                                                                    have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q63 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q16.run i)).levels)
                                                                    (q18 : Rep q16.stage i q17) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q16.run i))
                                                                    (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :);
                                                                    have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q16.run i)).copies) (@Transfer.Prog.models_empty q16.stage) q30 :);
                                                                    have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q61 := (fun (q19 : ShelfModel.Sample → Bool) (q20 : Rep q16.stage b q19) => have q60 := (fun
                                                                    (q33 : Reidx q16.stage) (q34 : (i : ShelfModel.Sample) → Fin (q2 (q16.run (q33.run i))).copies) (q35 : Rep q33.stage c q34) => have q37 := (Transfer.Prog.models_push _
                                                                    (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q16.run (q33.run i))).levels) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                                    (Transfer.doneClose _ _ q11) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _
                                                                    (Rep.reidx q3 q16) q33))) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                    (GermKit.U.standard Type) _ Level _ (fun i => Fin (q2 (q16.run (q33.run i))).levels) (@Transfer.Prog.models_empty q33.stage) q38 :);
                                                                    have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q33.stage)
                                                                    (@Transfer.tr_std q33.stage Type Bool) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q16.run (q33.run i))).copies)
                                                                    (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                    (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q16) q33))) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :);
                                                                    have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Copy _ (fun i => Fin (q2 (q16.run (q33.run i))).copies) q40 q42 :);
                                                                    have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q36 _
                                                                    (fun i => Bool × Fin (q2 (q16.run (q33.run i))).copies) q39 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed Bool) _ b _ (fun i => q19
                                                                    (q33.run i)) q43 (Rep.reidx q20 q33) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Copy _ c _ q34 q46 q35 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                    (@ipair._proof_1 (fixed Bool) Copy b c) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Level _ i _ (fun i => q17 (q33.run i)) q45
                                                                    (Rep.reidx q18 q33) :); have q51 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q36 (Transfer.Prog.push
                                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Level q50 i) (ipair b c) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q16.run (q33.run i))).levels⟩, Bool × Fin (q2 (q16.run
                                                                    (q33.run i))).copies⟩, q17 (q33.run i)⟩) (fun i => (q19 (q33.run i), q34 i)) q49 q48 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Level q36 i
                                                                    (ipair b c)) _ q51 :); have q53 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Level q36) q50 (row i b c)
                                                                    (fun i => ⟨⟨PUnit.unit, Fin (q2 (q16.run (q33.run i))).levels⟩, Bool × Fin (q2 (q16.run (q33.run i))).copies⟩) (fun i => (q17 (q33.run i), q19
                                                                    (q33.run i), q34 i)) q45 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Level q36 (row i b c)) _ q53 :); have q55 := (Transfer.tr_eq _ _ (rowLevel
                                                                    (row i b c)) _ _ _ q54 (Rep.reidx q18 q33) :); have q58 := (fun (q56 : ShelfModel.Sample) => q0 (q2 (q16.run (q33.run q56))) (q17 (q33.run q56)) (q19 (q33.run q56))
                                                                    (q34 q56) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q55 q58) :) :); (Transfer.discharge _ _ Copy _ _ q32 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q16.stage Type Bool) q61 :) :); (Transfer.discharge _ _ Level _ _ q15 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q64 :)
                                                                  exact Transfer.doneClose _ _ q66); clear i b c rowLevel_row; intro capture i b c); rfl
@[simp] theorem rowBit_row : rowBit (row i b c) = b := by (suffices q0 : ∀ (capture : Rack) (i : Fin capture.levels) (b : Bool) (c : Fin capture.copies), (i, b, c).2.1 = b from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Rack) (q6 : Rep q4 rack q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                (fixed Rack) _ rack _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.levels) _ (fixed ℕ) _ q7
                                                                (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Rack) q9 :)
                                                              have q28 := fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → Rack) (q23 : Rep q21 rack q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                (fixed Rack) _ rack _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.copies) _ (fixed ℕ) _ q24
                                                                (@Transfer.tr_std q21 Type ℕ) :); (Transfer.doneBase q21 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Rack) q26 :)
                                                              let q36 := ProdObj (fixed Bool) Copy
                                                              let q37 := row i b c
                                                              let q38 := GermKit.U.standard Type
                                                              let q51 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q38 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q38 Transfer.Prog.empty Level) q36
                                                              have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :);
                                                                have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q13 :);
                                                                have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q66 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q16.run i)).levels)
                                                                (q18 : Rep q16.stage i q17) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
                                                                (Rep.reidx q3 q16) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                (fixed ℕ) _ copyCount _ (fun i => (q2 (q16.run i)).copies) (@Transfer.Prog.models_empty q16.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                Fin ρ.2) _ _ q31 :); have q64 := (fun (q19 : ShelfModel.Sample → Bool) (q20 : Rep q16.stage b q19) => have q63 := (fun (q33 : Reidx q16.stage)
                                                                (q34 : (i : ShelfModel.Sample) → Fin (q2 (q16.run (q33.run i))).copies) (q35 : Rep q33.stage c q34) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _
                                                                (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type Bool) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                (fixed ℕ) _ copyCount _ (fun i => (q2 (q16.run (q33.run i))).copies) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q28) _
                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q16) q33))) :);
                                                                have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ Copy _ (fun i => Fin (q2 (q16.run
                                                                (q33.run i))).copies) q39 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q16.run (q33.run i))).levels)
                                                                (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q11) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q16) q33))) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :);
                                                                have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ Level _ (fun i => Fin (q2 (q16.run (q33.run i))).levels) (@Transfer.Prog.models_empty q33.stage) q44 :);
                                                                have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ q36 _ (fun i => Bool × Fin (q2 (q16.run (q33.run i))).copies) q45 (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :);
                                                                have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed Bool) _ b _ (fun i => q19 (q33.run i)) q42 (Rep.reidx q20 q33) :); have q48 := (Transfer.Prog.models_push _
                                                                (fun ρ => ρ.1.2) Copy _ c _ q34 q47 q35 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (fixed Bool) Copy b c) _ q48 :);
                                                                have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Level _ i _ (fun i => q17 (q33.run i)) q46 (Rep.reidx q18 q33) :); have q52 := (@Transfer.Prog.models_push q33.stage
                                                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q36 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Level q51 i) (ipair b c)
                                                                (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q16.run (q33.run i))).levels⟩, Bool × Fin (q2 (q16.run (q33.run i))).copies⟩, q17 (q33.run i)⟩) (fun i => (q19
                                                                (q33.run i), q34 i)) q50 q49 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Level q36 i (ipair b c)) _ q52 :);
                                                                have q54 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Level q36) q51 q37 (fun i => ⟨⟨PUnit.unit, Fin (q2
                                                                (q16.run (q33.run i))).levels⟩, Bool × Fin (q2 (q16.run (q33.run i))).copies⟩) (fun i => (q17 (q33.run i), q19 (q33.run i), q34 i)) q46 q53 :);
                                                                have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Level q36 q37) _ q54 :); have q56 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                (fun ρ => ρ.1.2 × ρ.2) q36 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q38 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q38 Transfer.Prog.empty
                                                                (fixed Bool)) Copy) (isnd q37) (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q2 (q16.run (q33.run i))).copies⟩) (fun i => (q17 (q33.run i), q19 (q33.run i), q34 i).2) q42 q55 :);
                                                                have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (fixed Bool) Copy (isnd q37)) _ q56 :); have q58 := (Transfer.tr_eq _ _ (rowBit q37) _ _ _ q57
                                                                (Rep.reidx q20 q33) :); have q61 := (fun (q59 : ShelfModel.Sample) => q0 (q2 (q16.run (q33.run q59))) (q17 (q33.run q59)) (q19 (q33.run q59)) (q34 q59) :);
                                                                (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q58 q61) :) :); (Transfer.discharge _ _ Copy _ _ q32 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                (@Transfer.tr_std q16.stage Type Bool) q64 :) :); (Transfer.discharge _ _ Level _ _ q15 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q67 :)
                                                              exact Transfer.doneClose _ _ q69); clear i b c rowBit_row; intro capture i b c); rfl
@[simp] theorem rowCopy_row : rowCopy (row i b c) = c := by (suffices q0 : ∀ (capture : Rack) (i : Fin capture.levels) (b : Bool) (c : Fin capture.copies), (i, b, c).2.2 = c from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Rack) (q6 : Rep q4 rack q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                  (fixed Rack) _ rack _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.levels) _ (fixed ℕ) _ q7
                                                                  (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Rack) q9 :)
                                                                have q28 := fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → Rack) (q23 : Rep q21 rack q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Rack) (fixed Rack) _ rack _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.copies) _ (fixed ℕ) _ q24
                                                                  (@Transfer.tr_std q21 Type ℕ) :); (Transfer.doneBase q21 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Rack) q26 :)
                                                                let q36 := ProdObj (fixed Bool) Copy
                                                                let q37 := row i b c
                                                                let q38 := GermKit.U.standard Type
                                                                let q51 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q38 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q38 Transfer.Prog.empty Level) q36
                                                                have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                  (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :);
                                                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q13 :);
                                                                  have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q65 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q16.run i)).levels)
                                                                  (q18 : Rep q16.stage i q17) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q16.run i))
                                                                  (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :);
                                                                  have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q16.run i)).copies) (@Transfer.Prog.models_empty q16.stage) q30 :);
                                                                  have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q63 := (fun (q19 : ShelfModel.Sample → Bool) (q20 : Rep q16.stage b q19) => have q62 := (fun
                                                                  (q33 : Reidx q16.stage) (q34 : (i : ShelfModel.Sample) → Fin (q2 (q16.run (q33.run i))).copies) (q35 : Rep q33.stage c q34) => have q39 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Type) q38 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type Bool) :);
                                                                  have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q16.run (q33.run i))).copies) (@Transfer.Prog.models_empty q33.stage)
                                                                  (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage)
                                                                  (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q16) q33))) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Type) q38 _ Copy _ (fun i => Fin (q2 (q16.run (q33.run i))).copies) q39 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _
                                                                  (fun i => (q2 (q16.run (q33.run i))).levels) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q11) _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q16) q33))) :);
                                                                  have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ Level _ (fun i => Fin (q2 (q16.run
                                                                  (q33.run i))).levels) (@Transfer.Prog.models_empty q33.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q38 _ q36 _ (fun i => Bool × Fin (q2 (q16.run
                                                                  (q33.run i))).copies) q45 (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed Bool) _ b _ (fun i => q19
                                                                  (q33.run i)) q42 (Rep.reidx q20 q33) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Copy _ c _ q34 q47 q35 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@ipair._proof_1 (fixed Bool) Copy b c) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Level _ i _ (fun i => q17 (q33.run i)) q46 (Rep.reidx q18 q33) :);
                                                                  have q52 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q36 (Transfer.Prog.push
                                                                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Level q51 i) (ipair b c) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q16.run (q33.run i))).levels⟩, Bool × Fin (q2 (q16.run
                                                                  (q33.run i))).copies⟩, q17 (q33.run i)⟩) (fun i => (q19 (q33.run i), q34 i)) q50 q49 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Level q36 i
                                                                  (ipair b c)) _ q52 :); have q54 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Level q36) q51 q37 (fun i =>
                                                                  ⟨⟨PUnit.unit, Fin (q2 (q16.run (q33.run i))).levels⟩, Bool × Fin (q2 (q16.run (q33.run i))).copies⟩) (fun i => (q17 (q33.run i), q19 (q33.run i), q34 i)) q46 q53 :);
                                                                  have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Level q36 q37) _ q54 :); have q56 := (@Transfer.Prog.models_push q33.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                                  (fun ρ => ρ.1.2 × ρ.2) q36 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q38 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q38 Transfer.Prog.empty
                                                                  (fixed Bool)) Copy) (isnd q37) (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q2 (q16.run (q33.run i))).copies⟩) (fun i => (q17 (q33.run i), q19 (q33.run i), q34 i).2) q42 q55 :);
                                                                  have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (fixed Bool) Copy (isnd q37)) _ q56 :); have q60 := (fun (q58 : ShelfModel.Sample) => q0 (q2 (q16.run
                                                                  (q33.run q58))) (q17 (q33.run q58)) (q19 (q33.run q58)) (q34 q58) :); have q61 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (rowCopy q37) _ _ _ q57 q35) q60 :);
                                                                  (Transfer.doneBase q33.stage _ q61 :) :); (Transfer.discharge _ _ Copy _ _ q32 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type Bool) q63 :) :);
                                                                  (Transfer.discharge _ _ Level _ _ q15 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q66 :)
                                                                exact Transfer.doneClose _ _ q68); clear i b c rowCopy_row; intro capture i b c); rfl

@[simp] theorem row_eta (r : Row) : row (rowLevel r) (rowBit r) (rowCopy r) = r := by
  (suffices q0 : ∀ (capture : Rack) (r : Fin capture.levels × Bool × Fin capture.copies), (r.1, r.2.1, r.2.2) = r from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Rack) (q6 : Rep q4 rack q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q5
        (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.levels) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Rack) q9 :)
      let q16 := GermKit.U.standard Type
      have q26 := fun (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → Rack) (q21 : Rep q19 rack q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q20
        (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.copies) _ (fixed ℕ) _ q22 (@Transfer.tr_std q19 Type ℕ) :); (Transfer.doneBase q19 _ q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Rack) q24 :)
      let q32 := ProdObj (fixed Bool) Copy
      have q38 := @ipair._proof_1 Level q32 (rowLevel r) (ipair (rowBit r) (rowCopy r))
      have q50 := @ipair._proof_1 (fixed Bool) Copy (rowBit r) (rowCopy r)
      have q65 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q63 := (fun
        (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q15 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q26) _ q12 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 i).copies) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ Copy _ (fun i => Fin (q2 i).copies) q18 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q32 _ (fun i => Bool × Fin (q2 i).copies) q17 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q62 := (fun (q35 : Reidx q1)
        (q36 : (i : ShelfModel.Sample) → Fin (q2 (q35.run i)).levels × Bool × Fin (q2 (q35.run i)).copies) (q37 : Rep q35.stage r q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2
        (q35.run i)).levels) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q11) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q35))) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ Level _ (fun i => Fin (q2 (q35.run i)).levels)
        (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage Type Bool) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q35.run i)).copies) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q26) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx q1 _ _ _ q2 q3 q35))) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ Copy _ (fun i => Fin (q2 (q35.run i)).copies) q42 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q32 _ (fun i => Bool × Fin (q2 (q35.run i)).copies) q41 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Level q32 r) _
        (@Transfer.Prog.models_push _ _ _ _ _ r _ q36 q47 q37) :); have q49 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Level (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty Level) q32) (rowLevel r) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q35.run i)).levels⟩, Bool × Fin (q2 (q35.run i)).copies⟩) (fun i => (q36 i).1) q47 q48 :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Level q32 r) _ (@Transfer.Prog.models_push _ _ _ _ _ r _ q36 q47 q37) :); have q52 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 × ρ.2) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (fixed Bool)) Copy) (isnd r) (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q2
        (q35.run i)).copies⟩) (fun i => (q36 i).2) q45 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (fixed Bool) Copy (isnd r)) _ q52 :); have q54 := (@Transfer.Prog.models_push q35.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed Bool) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (fixed Bool)) Copy)
        (rowBit r) (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q2 (q35.run i)).copies⟩) (fun i => (q36 i).2.1) q45 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (fixed Bool) Copy (isnd r)) _ q52 :);
        have q56 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) Copy (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed Bool) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (fixed Bool)) Copy) (rowBit r)) (rowCopy r) (fun i => ⟨⟨⟨PUnit.unit, Bool⟩, Fin (q2
        (q35.run i)).copies⟩, (q36 i).2.1⟩) (fun i => (q36 i).2.2) q54 q55 :); have q57 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q32 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Level (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty Level) q32) (rowLevel r)) (ipair
        (rowBit r) (rowCopy r)) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q35.run i)).levels⟩, Bool × Fin (q2 (q35.run i)).copies⟩, (q36 i).1⟩) (fun i => ((q36 i).2.1, (q36 i).2.2)) q49 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q56) :);
        have q58 := (Transfer.tr_eq _ _ (row (rowLevel r) (rowBit r) (rowCopy r)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q57) q37 :); have q60 := (fun (q59 : ShelfModel.Sample) => q0 (q2 (q35.run q59)) (q36 q59) :);
        (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q58 q60) :) :); (Transfer.discharge _ _ Row _ _ q34 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q63 :)
      exact Transfer.doneClose _ _ q65); clear r; intro capture r); rfl

@[simp] theorem row_inj (i' : Level) (b' : Hy Bool) (c' : Copy) :
    row i b c = row i' b' c' ↔ i = i' ∧ b = b' ∧ c = c' := by (suffices q0 : ∀ (capture : Rack) (i : Fin capture.levels) (b : Bool) (c : Fin capture.copies) (i' : Fin capture.levels) (b' : Bool)
                                                                 (c' : Fin capture.copies), (i, b, c) = (i', b', c') ↔ i = i' ∧ b = b' ∧ c = c' from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  let q4 := fixed Rack
                                                                  have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Rack) (q7 : Rep q5 rack q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Rack) q4 _ rack _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.levels) _ (fixed ℕ) _ q8
                                                                    (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Rack) q10 :)
                                                                  have q29 := fun (q22 : ShelfModel.Stage) => have q27 := (fun (q23 : ShelfModel.Sample → Rack) (q24 : Rep q22 rack q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Rack) q4 _ rack _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.copies) _ (fixed ℕ) _ q25
                                                                    (@Transfer.tr_std q22 Type ℕ) :); (Transfer.doneBase q22 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Rack) q27 :)
                                                                  let q51 := ProdObj (fixed Bool) Copy
                                                                  let q66 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                    (GermKit.U.standard Type) Transfer.Prog.empty Level) q51
                                                                  have q95 := fun (q1 : ShelfModel.Stage) => have q93 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :);
                                                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q14 :);
                                                                    have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q92 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → Fin (q2 (q17.run i)).levels)
                                                                    (q19 : Rep q17.stage i q18) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
                                                                    (Rep.reidx q3 q17) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                    (fixed ℕ) _ copyCount _ (fun i => (q2 (q17.run i)).copies) (@Transfer.Prog.models_empty q17.stage) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                    Fin ρ.2) _ _ q32 :); have q90 := (fun (q20 : ShelfModel.Sample → Bool) (q21 : Rep q17.stage b q20) => have q89 := (fun (q34 : Reidx q17.stage)
                                                                    (q35 : (i : ShelfModel.Sample) → Fin (q2 (q17.run (q34.run i))).copies) (q36 : Rep q34.stage c q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                    (fixed ℕ) _ levelCount _ (fun i => (q2 (q17.run (q34.run i))).levels) (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                                    (Transfer.doneClose _ _ q12) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ q4 _ _ _
                                                                    (Rep.reidx q3 q17) q34))) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q37 :); have q88 := (fun (q39 : Reidx q34.stage)
                                                                    (q40 : (i : ShelfModel.Sample) → Fin (q2 (q17.run (q34.run (q39.run i)))).levels) (q41 : Rep q39.stage i' q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Rack) q4 _ rack _ (fun i => q2 (q17.run (q34.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q34) q39) :);
                                                                    have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i =>
                                                                    (q2 (q17.run (q34.run (q39.run i)))).copies) (@Transfer.Prog.models_empty q39.stage) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q46 :);
                                                                    have q86 := (fun (q42 : ShelfModel.Sample → Bool) (q43 : Rep q39.stage b' q42) => have q85 := (fun (q48 : Reidx q39.stage) (q49 : (i : ShelfModel.Sample) → Fin (q2 (q17.run
                                                                    (q34.run (q39.run (q48.run i))))).copies) (q50 : Rep q48.stage c' q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2
                                                                    (q17.run (q34.run (q39.run (q48.run i))))).levels) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q12) _
                                                                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
                                                                    (Rep.reidx q3 q17) q34) q39) q48))) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                    (GermKit.U.standard Type) _ Level _ (fun i => Fin (q2 (q17.run (q34.run (q39.run (q48.run i))))).levels) (@Transfer.Prog.models_empty q48.stage) q53 :);
                                                                    have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q48.stage)
                                                                    (@Transfer.tr_std q48.stage Type Bool) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q17.run (q34.run (q39.run
                                                                    (q48.run i))))).copies) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push _
                                                                    (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q34) q39) q48))) :);
                                                                    have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Copy _
                                                                    (fun i => Fin (q2 (q17.run (q34.run (q39.run (q48.run i))))).copies) q55 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :);
                                                                    have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q51 _ (fun i => Bool × Fin (q2 (q17.run (q34.run (q39.run
                                                                    (q48.run i))))).copies) q54 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Level _ i _ (fun i => q18 (q34.run (q39.run (q48.run i)))) q60
                                                                    (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q18 q19 q34) q39) q48) :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx q21 q34) q39) q48 :);
                                                                    have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed Bool) _ b _ (fun i => q20 (q34.run (q39.run (q48.run i)))) q58 q62 :);
                                                                    have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Copy _ c _ (fun i => q35 (q39.run (q48.run i))) q63 (@Rep.reidx _ _ _ c _
                                                                    (@Rep.reidx _ _ _ c q35 q36 q39) q48) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (fixed Bool) Copy b c) _ q64 :);
                                                                    have q67 := (@Transfer.Prog.models_push q48.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q51 (Transfer.Prog.push
                                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Level q66 i) (ipair b c) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q17.run (q34.run (q39.run
                                                                    (q48.run i))))).levels⟩, Bool × Fin (q2 (q17.run (q34.run (q39.run (q48.run i))))).copies⟩, q18 (q34.run (q39.run (q48.run i)))⟩) (fun i => (q20 (q34.run (q39.run
                                                                    (q48.run i))), q35 (q39.run (q48.run i)))) q61 q65 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Level q51 i (ipair b c)) _ q67 :);
                                                                    have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed Bool) _ b' _ (fun i => q42 (q48.run i)) q58 (Rep.reidx q43 q48) :);
                                                                    have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Copy _ c' _ q49 q69 q50 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1
                                                                    (fixed Bool) Copy b' c') _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Level _ i' _ (fun i => q40 (q48.run i)) q60
                                                                    (@Rep.reidx _ _ _ i' q40 q41 q48) :); have q73 := (@Transfer.Prog.models_push q48.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q51
                                                                    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Level q66 i') (ipair b' c') (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q17.run (q34.run (q39.run
                                                                    (q48.run i))))).levels⟩, Bool × Fin (q2 (q17.run (q34.run (q39.run (q48.run i))))).copies⟩, q40 (q48.run i)⟩) (fun i => (q42 (q48.run i), q49 i)) q72 q71 :);
                                                                    have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Level q51 i' (ipair b' c')) _ q73 :); have q75 := (Transfer.tr_eq _ _ (row i b c)
                                                                    (row i' b' c') _ _ q68 q74 :); have q76 := (Transfer.tr_eq _ _ _ _ _ _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q18 q19 q34) q39) q48)
                                                                    (@Rep.reidx _ _ _ i' q40 q41 q48) :); have q77 := (Transfer.tr_eq _ _ _ _ _ _ q62 (Rep.reidx q43 q48) :); have q78 := (Transfer.tr_and _ _ _ _ q77
                                                                    (@Transfer.tr_eq _ _ _ c c' _ q49 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q35 q36 q39) q48) q50) :); have q79 := (Transfer.tr_iff _ _ _ _ q75
                                                                    (Transfer.tr_and _ _ _ _ q76 q78) :); have q83 := (fun (q80 : ShelfModel.Sample) => let q81 := (q34.run (q39.run (q48.run q80)) :); (q0 (q2 (q17.run q81)) (q18 q81)
                                                                    (q20 q81) (q35 (q39.run (q48.run q80))) (q40 (q48.run q80)) (q42 (q48.run q80)) (q49 q80) :) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q79 q83) :) :);
                                                                    (Transfer.discharge _ _ Copy _ _ q47 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39.stage Type Bool) q86 :) :);
                                                                    (Transfer.discharge _ _ Level _ _ q38 q88 :) :); (Transfer.discharge _ _ Copy _ _ q33 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q17.stage Type Bool) q90 :) :); (Transfer.discharge _ _ Level _ _ q16 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q93 :)
                                                                  exact Transfer.doneClose _ _ q95); clear i b c row_inj i' b' c'; intro capture i b c i' b' c'); simp
end

theorem col_cases (u : Col) :
    (∃ k : Marker, u = markCol k) ∨ (∃ b : Bit, u = bitCol b) := by
  (suffices q0 : ∀ (capture : Rack), ∀ (x3 : Rack.Col capture), @Or (@Exists (Fin capture.markers) (fun (k : Fin capture.markers) => @Eq (Rack.Col capture) x3 (Sum.inl k))) (@Exists (Fin
     (Rack.slots capture) × Fin capture.breadth × Fin capture.batch × Bool) (fun (b : Fin (Rack.slots capture) × Fin capture.breadth × Fin capture.batch × Bool) => @Eq (Rack.Col capture) x3 (Sum.inr b))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Rack) (q9 : Rep q7 rack q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.markers) _ (fixed ℕ) _ q10 (@Transfer.tr_std q7 Type ℕ) :); (Transfer.doneBase q7 _ q11 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Rack) q12 :)
      have q54 := fun (q47 : ShelfModel.Stage) => have q52 := (fun (q48 : ShelfModel.Sample → Rack) (q49 : Rep q47 rack q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q48
        (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.slots ρ.2) _ (fixed ℕ) _ q50 (@Transfer.tr_std q47 Type ℕ) :); (Transfer.doneBase q47 _ q51 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Rack) q52 :)
      let q58 := GermKit.U.standard Type
      have q67 := fun (q60 : ShelfModel.Stage) => have q65 := (fun (q61 : ShelfModel.Sample → Rack) (q62 : Rep q60 rack q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q61
        (@Transfer.Prog.models_empty q60) q62 :); have q64 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.breadth) _ (fixed ℕ) _ q63 (@Transfer.tr_std q60 Type ℕ) :); (Transfer.doneBase q60 _ q64 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 Type Rack) q65 :)
      have q79 := fun (q72 : ShelfModel.Stage) => have q77 := (fun (q73 : ShelfModel.Sample → Rack) (q74 : Rep q72 rack q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q73
        (@Transfer.Prog.models_empty q72) q74 :); have q76 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.batch) _ (fixed ℕ) _ q75 (@Transfer.tr_std q72 Type ℕ) :); (Transfer.doneBase q72 _ q76 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type Rack) q77 :)
      let q86 := ProdObj Batch (fixed Bool)
      have q133 := fun (q1 : ShelfModel.Stage) => have q131 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q129 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Rack.Col (q2 (q4.run i)))
        (q6 : Rep q4.stage u q5) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerCount _ (fun i => (q2 (q4.run i)).markers)
        (@Transfer.Prog.models_empty q4.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q45 := (fun (q19 : Obj.El Marker) (q20 : Reidx q4.stage) (q21 : (i : ShelfModel.Sample) → Fin (q2 (q4.run
        (q20.run i))).markers) (q22 : Rep q20.stage q19 q21) => have q40 := (fun (q23 : ShelfModel.Stage) => have q38 := (fun (q24 : ShelfModel.Sample → Rack) (q25 : Rep q23 rack q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        Rack) (fixed Rack) _ rack _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ markerCount _ (fun i => (q24 i).markers) (@Transfer.Prog.models_empty q23) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q37 := (fun (q30 : Reidx q23)
        (q31 : (i : ShelfModel.Sample) → Fin (q24 (q30.run i)).markers) (q32 : Rep q30.stage q19 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q24 (q30.run i))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q25 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2.markers) Marker _ q19 _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Rack.Col ρ.2) _ _ q33 :); have q36 := (@Transfer.Prog.fits q30.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin ρ.2.markers) (fun ρ => Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack)
        (fun ρ => Fin ρ.2.markers) Marker (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) q19) Col (fun i => ⟨⟨PUnit.unit, q24 (q30.run i)⟩, q31 i⟩) q34 q35 :); (Transfer.doneBase q30.stage _ q36 :) :);
        (Transfer.discharge _ _ Marker _ _ q29 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Rack) q38 :) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q4.run
        (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q4) q20) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2.markers) Marker _ q19 _ q21 q41 q22 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q42 :); (Transfer.tr_eq _ _ _ (markCol q19) _ _ (Rep.reidx q6 q20) q43 :) :); have q46 := (Transfer.tr_ex Marker _ (fun k => u = markCol k) (fun i k =>
        q5 i = Sum.inl k) q18 q45 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q15 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ slotCount _ (fun i => Rack.slots (q2 (q4.run i)))
        (@Transfer.Prog.models_empty q4.stage) q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ BitSlot _ (fun i => Fin (Rack.slots (q2
        (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q57 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q15 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ maskCount _
        (fun i => (q2 (q4.run i)).breadth) (@Transfer.Prog.models_empty q4.stage) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ Mask _
        (fun i => Fin (q2 (q4.run i)).breadth) (@Transfer.Prog.models_empty q4.stage) q70 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q15 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ batchCount _ (fun i => (q2 (q4.run i)).batch) (@Transfer.Prog.models_empty q4.stage) q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q58 _ Batch _ (fun i => Fin (q2 (q4.run i)).batch) (@Transfer.Prog.models_empty q4.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (fixed Bool) _ (fun i => Bool) q83
        (@Transfer.tr_std q4.stage Type Bool) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q86 _ (fun i => Fin (q2
        (q4.run i)).batch × Bool) q71 q85 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (ProdObj Mask q86) _ (fun i => Fin (q2
        (q4.run i)).breadth × Fin (q2 (q4.run i)).batch × Bool) q59 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q124 := (fun (q91 : Obj.El Bit) (q92 : Reidx q4.stage)
        (q93 : (i : ShelfModel.Sample) → Fin (Rack.slots (q2 (q4.run (q92.run i)))) × Fin (q2 (q4.run (q92.run i))).breadth × Fin (q2 (q4.run (q92.run i))).batch × Bool) (q94 : Rep q92.stage q91 q93) => have q121 := (fun
        (q95 : ShelfModel.Stage) => have q119 := (fun (q96 : ShelfModel.Sample → Rack) (q97 : Rep q95 rack q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q96 (@Transfer.Prog.models_empty q95) q97 :);
        have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ slotCount _ (fun i => Rack.slots (q96 i))
        (@Transfer.Prog.models_empty q95) q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ BitSlot _ (fun i => Fin (Rack.slots (q96 i)))
        (@Transfer.Prog.models_empty q95) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ Mask _ (fun i => Fin (q96 i).breadth) (@Transfer.Prog.models_empty q95) (@Transfer.Prog.rep_readType q95 _ _ _ _
        (@Transfer.Prog.models_push q95 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q95) (@Transfer.Prog.rep_read q95 _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q98))) :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q58 _ Batch _ (fun i => Fin (q96 i).batch) (@Transfer.Prog.models_empty q95) (@Transfer.Prog.rep_readType q95 _ _ _ _ (@Transfer.Prog.models_push q95 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q95)
        (@Transfer.Prog.rep_read q95 _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q98))) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (fixed Bool) _ (fun i => Bool) q104 (@Transfer.tr_std q95 Type Bool) :);
        have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q86 _ (fun i => Fin (q96 i).batch × Bool) q103 q106 :);
        have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ (ProdObj Mask q86) _ (fun i => Fin (q96 i).breadth × Fin
        (q96 i).batch × Bool) q102 q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q109 :); have q118 := (fun (q111 : Reidx q95) (q112 : (i : ShelfModel.Sample) → Fin (Rack.slots (q96 (q111.run i))) × Fin (q96
        (q111.run i)).breadth × Fin (q96 (q111.run i)).batch × Bool) (q113 : Rep q111.stage q91 q112) => have q114 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q96 (q111.run i))
        (@Transfer.Prog.models_empty q111.stage) (Rep.reidx q97 q111) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit _ q91 _ q112 q114 q113 :);
        have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q114 :); have q117 := (@Transfer.Prog.fits q111.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) (fun ρ =>
        Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
        (fixed Rack) Transfer.Prog.empty rack) q91) Col (fun i => ⟨⟨PUnit.unit, q96 (q111.run i)⟩, q112 i⟩) q115 q116 :); (Transfer.doneBase q111.stage _ q117 :) :); (Transfer.discharge _ _ Bit _ _ q110 q118 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type Rack) q119 :) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q121) _ (@Transfer.Prog.models_push _ _ _ _ _ q91 _ q93
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q92)) q94) :); (Transfer.tr_eq _ _ _ (bitCol q91) _ _ (Rep.reidx q6 q92) q122 :) :);
        have q125 := (Transfer.tr_ex Bit _ (fun b => u = bitCol b) (fun i b => q5 i = Sum.inr b) q90 q124 :); have q127 := (fun (q126 : ShelfModel.Sample) => q0 (q2 (q4.run q126)) (q5 q126) :); have q128 := (Transfer.finish _ _
        (Transfer.tr_or _ _ _ _ q46 q125) q127 :); (Transfer.doneBase q4.stage _ q128 :) :); (Transfer.discharge _ _ Col _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3)) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q131 :)
      exact Transfer.doneClose _ _ q133); clear u; intro capture u)
  cases u with
  | inl k => exact Or.inl ⟨k,rfl⟩
  | inr b => exact Or.inr ⟨b,rfl⟩

@[simp] theorem markCol_inj {k k' : Marker} :
    markCol k = markCol k' ↔ k = k' := by (suffices q0 : ∀ (capture : Rack) {k k' : Fin capture.markers}, Eq (α := Rack.Col capture) (Sum.inl k) (Sum.inl k') ↔ k = k' from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q4 := fixed Rack
                                              have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Rack) (q7 : Rep q5 rack q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q6
                                                (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.markers) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Rack) q10 :)
                                              let q38 := Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q4 Transfer.Prog.empty rack
                                              have q43 := fun (q25 : ShelfModel.Stage) => have q41 := (fun (q26 : ShelfModel.Sample → Rack) (q27 : Rep q25 rack q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q26
                                                (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                (fixed ℕ) _ markerCount _ (fun i => (q26 i).markers) (@Transfer.Prog.models_empty q25) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q40 := (fun
                                                (q32 : Reidx q25) (q33 : (i : ShelfModel.Sample) → Fin (q26 (q32.run i)).markers) (q34 : Rep q32.stage k q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i =>
                                                q26 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q27 q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2.markers) Marker _ k _ q33 q35 q34 :);
                                                have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q35 :); have q39 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin ρ.2.markers) (fun ρ =>
                                                Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin ρ.2.markers) Marker q38 k) Col (fun i => ⟨⟨PUnit.unit, q26
                                                (q32.run i)⟩, q33 i⟩) q36 q37 :); (Transfer.doneBase q32.stage _ q39 :) :); (Transfer.discharge _ _ Marker _ _ q31 q40 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type Rack) q41 :)
                                              have q64 := fun (q47 : ShelfModel.Stage) => have q62 := (fun (q48 : ShelfModel.Sample → Rack) (q49 : Rep q47 rack q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q48
                                                (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q50 :); have q52 := (@Transfer.Prog.models_push q47 (PUnit.{1}) (fun ρ =>
                                                ℕ) (fixed ℕ) Transfer.Prog.empty markerCount (fun i => PUnit.unit) (fun i => (q48 i).markers) (@Transfer.Prog.models_empty q47) q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                Fin ρ.2) _ _ q52 :); have q61 := (fun (q54 : Reidx q47) (q55 : (i : ShelfModel.Sample) → Fin (q48 (q54.run i)).markers) (q56 : Rep q54.stage k' q55) => have q57 := (Transfer.Prog.models_push _
                                                (fun ρ => Rack) q4 _ rack _ (fun i => q48 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q49 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Fin ρ.2.markers) Marker _ k' _ q55 q57 q56 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q57 :); have q60 := (@Transfer.Prog.fits.{0, 0} q54.stage
                                                ((ρ : (_ : PUnit.{1}) × Rack) × Fin ρ.2.markers) (fun ρ => Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ =>
                                                Fin ρ.2.markers) Marker q38 k') Col (fun i => ⟨⟨PUnit.unit, q48 (q54.run i)⟩, q55 i⟩) q58 q59 :); (Transfer.doneBase q54.stage _ q60 :) :); (Transfer.discharge _ _ Marker _ _ q53 q61 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Rack) q62 :)
                                              have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                (fixed ℕ) _ markerCount _ (fun i => (q2 i).markers) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q74 := (fun
                                                (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → Fin (q2 (q17.run i)).markers) (q19 : Rep q17.stage k q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerCount _
                                                (fun i => (q2 (q17.run i)).markers) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q12) _ (@Transfer.Prog.models_push _
                                                (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q17))) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :);
                                                have q73 := (fun (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → Fin (q2 (q17.run (q22.run i))).markers) (q24 : Rep q22.stage k' q23) => have q44 := (Transfer.Prog.models_push _
                                                (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q17.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q17) q22) :); have q45 := (Transfer.Prog.models_push _
                                                (fun ρ => Fin ρ.2.markers) Marker _ k _ (fun i => q18 (q22.run i)) q44 (Rep.reidx q19 q22) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q45 :);
                                                have q65 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2.markers) Marker _ k' _ q23 q44 q24 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q65 :);
                                                have q67 := (Transfer.tr_eq _ _ (markCol k) (markCol k') _ _ q46 q66 :); have q68 := (Transfer.tr_iff _ _ _ _ q67 (@Transfer.tr_eq _ _ _ k k' _ q23 (Rep.reidx q19 q22) q24) :);
                                                have q71 := (fun (q69 : ShelfModel.Sample) => @q0 (q2 (q17.run (q22.run q69))) (q18 (q22.run q69)) (q23 q69) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q68 q71) :) :);
                                                (Transfer.discharge _ _ Marker _ _ q21 q73 :) :); (Transfer.discharge _ _ Marker _ _ q16 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q75 :)
                                              exact Transfer.doneClose _ _ q77); clear k k'; intro capture k k'); simp

@[simp] theorem bitCol_inj {b b' : Bit} :
    bitCol b = bitCol b' ↔ b = b' := by (suffices q0 : ∀ (capture : Rack) {b b' : Fin (Rack.slots capture) × Fin capture.breadth × Fin capture.batch × Bool}, Eq (α := Rack.Col capture) (Sum.inr b) (Sum.inr b') ↔ b = b' from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let q4 := fixed Rack
                                            have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Rack) (q7 : Rep q5 rack q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q6
                                              (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.slots ρ.2) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :);
                                              (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Rack) q10 :)
                                            let q17 := GermKit.U.standard Type
                                            have q26 := fun (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → Rack) (q21 : Rep q19 rack q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q20
                                              (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.breadth) _ (fixed ℕ) _ q22 (@Transfer.tr_std q19 Type ℕ) :);
                                              (Transfer.doneBase q19 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Rack) q24 :)
                                            have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Rack) (q33 : Rep q31 rack q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q32
                                              (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.batch) _ (fixed ℕ) _ q34 (@Transfer.tr_std q31 Type ℕ) :);
                                              (Transfer.doneBase q31 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Rack) q36 :)
                                            let q45 := ProdObj Batch (fixed Bool)
                                            let q48 := ProdObj Mask q45
                                            let q94 := Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q4 Transfer.Prog.empty rack
                                            have q99 := fun (q72 : ShelfModel.Stage) => have q97 := (fun (q73 : ShelfModel.Sample → Rack) (q74 : Rep q72 rack q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q73
                                              (@Transfer.Prog.models_empty q72) q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                              (fixed ℕ) _ slotCount _ (fun i => Rack.slots (q73 i)) (@Transfer.Prog.models_empty q72) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q77 :);
                                              have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ BitSlot _ (fun i => Fin (Rack.slots (q73 i))) (@Transfer.Prog.models_empty q72) q78 :); have q80 := (Transfer.Prog.models_push _
                                              (fun ρ => Type) q17 _ Mask _ (fun i => Fin (q73 i).breadth) (@Transfer.Prog.models_empty q72) (@Transfer.Prog.rep_readType q72 _ _ _ _ (@Transfer.Prog.models_push q72 (PUnit.{1}) _ _ _ _ _ _
                                              (@Transfer.Prog.models_empty q72) (@Transfer.Prog.rep_read q72 _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q75))) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Batch _
                                              (fun i => Fin (q73 i).batch) (@Transfer.Prog.models_empty q72) (@Transfer.Prog.rep_readType q72 _ _ _ _ (@Transfer.Prog.models_push q72 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72)
                                              (@Transfer.Prog.rep_read q72 _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q75))) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed Bool) _ (fun i => Bool) q81
                                              (@Transfer.tr_std q72 Type Bool) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q45 _ (fun i =>
                                              Fin (q73 i).batch × Bool) q80 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q48 _ (fun i =>
                                              Fin (q73 i).breadth × Fin (q73 i).batch × Bool) q79 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :); have q96 := (fun (q88 : Reidx q72)
                                              (q89 : (i : ShelfModel.Sample) → Fin (Rack.slots (q73 (q88.run i))) × Fin (q73 (q88.run i)).breadth × Fin (q73 (q88.run i)).batch × Bool) (q90 : Rep q88.stage b q89) =>
                                              have q91 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q73 (q88.run i)) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q74 q88) :);
                                              have q92 := (Transfer.Prog.models_push _ (fun ρ => Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit _ b _ q89 q91 q90 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              Rack.Col ρ.2) _ _ q91 :); have q95 := (@Transfer.Prog.fits q88.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) (fun ρ =>
                                              Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit q94 b) Col
                                              (fun i => ⟨⟨PUnit.unit, q73 (q88.run i)⟩, q89 i⟩) q92 q93 :); (Transfer.doneBase q88.stage _ q95 :) :); (Transfer.discharge _ _ Bit _ _ q87 q96 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type Rack) q97 :)
                                            have q129 := fun (q103 : ShelfModel.Stage) => have q127 := (fun (q104 : ShelfModel.Sample → Rack) (q105 : Rep q103 rack q104) => have q106 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Rack) q4 _ rack _ q104 (@Transfer.Prog.models_empty q103) q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q106 :);
                                              have q108 := (@Transfer.Prog.models_push q103 (PUnit.{1}) (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty slotCount (fun i => PUnit.unit) (fun i => Rack.slots (q104 i))
                                              (@Transfer.Prog.models_empty q103) q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ BitSlot _
                                              (fun i => Fin (Rack.slots (q104 i))) (@Transfer.Prog.models_empty q103) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Mask _ (fun i => Fin (q104 i).breadth)
                                              (@Transfer.Prog.models_empty q103) (@Transfer.Prog.rep_readType q103 _ _ _ _ (@Transfer.Prog.models_push q103 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q103)
                                              (@Transfer.Prog.rep_read q103 _ _ _ q94 _ (Transfer.doneClose _ _ q26) _ q106))) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Batch _ (fun i => Fin (q104 i).batch)
                                              (@Transfer.Prog.models_empty q103) (@Transfer.Prog.rep_readType q103 _ _ _ _ (@Transfer.Prog.models_push q103 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q103)
                                              (@Transfer.Prog.rep_read q103 _ _ _ q94 _ (Transfer.doneClose _ _ q38) _ q106))) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed Bool) _ (fun i => Bool) q112
                                              (@Transfer.tr_std q103 Type Bool) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q45 _
                                              (fun i => Fin (q104 i).batch × Bool) q111 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Type) q17 _ q48 _ (fun i => Fin (q104 i).breadth × Fin (q104 i).batch × Bool) q110 q116 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q117 :); have q126 := (fun
                                              (q119 : Reidx q103) (q120 : (i : ShelfModel.Sample) → Fin (Rack.slots (q104 (q119.run i))) × Fin (q104 (q119.run i)).breadth × Fin (q104 (q119.run i)).batch × Bool)
                                              (q121 : Rep q119.stage b' q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q104 (q119.run i)) (@Transfer.Prog.models_empty q119.stage)
                                              (Rep.reidx q105 q119) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Fin
                                              (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit _ b' _ q120 q122 q121 :); have q125 := (@Transfer.Prog.fits q119.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin
                                              (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) (fun ρ => Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin
                                              (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit q94 b') Col (fun i => ⟨⟨PUnit.unit, q104 (q119.run i)⟩, q120 i⟩) q124 q123 :); (Transfer.doneBase q119.stage _ q125 :) :);
                                              (Transfer.discharge _ _ Bit _ _ q118 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 Type Rack) q127 :)
                                            have q141 := fun (q1 : ShelfModel.Stage) => have q139 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                              (fixed ℕ) _ slotCount _ (fun i => Rack.slots (q2 i)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :);
                                              have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ BitSlot _ (fun i => Fin (Rack.slots (q2 i))) (@Transfer.Prog.models_empty q1) q16 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (Transfer.doneClose _ _ q26) _ q13 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ maskCount _ (fun i => (q2 i).breadth) (@Transfer.Prog.models_empty q1) q27 :);
                                              have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Mask _ (fun i => Fin (q2 i).breadth)
                                              (@Transfer.Prog.models_empty q1) q29 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q13 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                              (fixed ℕ) _ batchCount _ (fun i => (q2 i).batch) (@Transfer.Prog.models_empty q1) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :);
                                              have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Batch _ (fun i => Fin (q2 i).batch) (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Type) q17 _ (fixed Bool) _ (fun i => Bool) q42 (@Transfer.tr_std q1 Type Bool) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :);
                                              have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q45 _ (fun i => Fin (q2 i).batch × Bool) q30 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :);
                                              have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q48 _ (fun i => Fin (q2 i).breadth × Fin (q2 i).batch × Bool) q18 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              ρ.1.2 × ρ.2) _ _ q49 :); have q138 := (fun (q51 : Reidx q1) (q52 : (i : ShelfModel.Sample) → Fin (Rack.slots (q2 (q51.run i))) × Fin (q2 (q51.run i)).breadth × Fin (q2 (q51.run i)).batch × Bool)
                                              (q53 : Rep q51.stage b q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ slotCount _ (fun i => Rack.slots (q2 (q51.run i))) (@Transfer.Prog.models_empty q51.stage)
                                              (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q12) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q51.stage)
                                              (@Rep.reidx q1 q4 _ _ q2 q3 q51))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ BitSlot _ (fun i =>
                                              Fin (Rack.slots (q2 (q51.run i)))) (@Transfer.Prog.models_empty q51.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ maskCount _ (fun i => (q2
                                              (q51.run i)).breadth) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q26) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                              (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q51))) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _
                                              (fun ρ => Type) q17 _ Mask _ (fun i => Fin (q2 (q51.run i)).breadth) (@Transfer.Prog.models_empty q51.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                              (fixed ℕ) _ batchCount _ (fun i => (q2 (q51.run i)).batch) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q38) _
                                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q51))) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ Batch _ (fun i => Fin (q2 (q51.run i)).batch) (@Transfer.Prog.models_empty q51.stage) q61 :);
                                              have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed Bool) _ (fun i => Bool) q62 (@Transfer.tr_std q51.stage Type Bool) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q45 _ (fun i => Fin (q2 (q51.run i)).batch × Bool) q59 q64 :); have q66 := (Transfer.Prog.rep_readType _
                                              (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q48 _ (fun i => Fin (q2 (q51.run i)).breadth × Fin (q2 (q51.run i)).batch × Bool) q56 q66 :);
                                              have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q137 := (fun (q69 : Reidx q51.stage) (q70 : (i : ShelfModel.Sample) → Fin (Rack.slots (q2 (q51.run
                                              (q69.run i)))) × Fin (q2 (q51.run (q69.run i))).breadth × Fin (q2 (q51.run (q69.run i))).batch × Bool) (q71 : Rep q69.stage b' q70) => have q100 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Rack) q4 _ rack _ (fun i => q2 (q51.run (q69.run i))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q3 q51) q69) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Fin
                                              (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit _ b _ (fun i => q52 (q69.run i)) q100 (@Rep.reidx _ _ _ b q52 q53 q69) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (Transfer.doneClose _ _ q99) _ q101 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q129) _ (@Transfer.Prog.models_push _ _ _ _ q94 b' _ q70 q100 q71) :);
                                              have q131 := (Transfer.tr_eq _ _ (bitCol b) (bitCol b') _ _ q102 q130 :); have q132 := (Transfer.tr_iff _ _ _ _ q131 (@Transfer.tr_eq _ _ _ b b' _ q70 (@Rep.reidx _ _ _ b q52 q53 q69) q71) :);
                                              have q135 := (fun (q133 : ShelfModel.Sample) => @q0 (q2 (q51.run (q69.run q133))) (q52 (q69.run q133)) (q70 q133) :); (Transfer.doneBase q69.stage _ (Transfer.finish _ _ q132 q135) :) :);
                                              (Transfer.discharge _ _ Bit _ _ q68 q137 :) :); (Transfer.discharge _ _ Bit _ _ q50 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q139 :)
                                            exact Transfer.doneClose _ _ q141); clear b b'; intro capture b b'); simp

@[simp] theorem markCol_ne_bitCol (k : Marker) (b : Bit) : markCol k ≠ bitCol b := by
  (suffices q0 : ∀ (capture : Rack), ∀ (x4 : Fin capture.markers), ∀ (x5 : Fin (Rack.slots capture) × Fin capture.breadth × Fin capture.batch × Bool), @Not (@Eq (Rack.Col capture) (Sum.inl x4) (Sum.inr x5)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Rack
      have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Rack) (q7 : Rep q5 rack q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q6 (@Transfer.Prog.models_empty q5) q7 :);
        have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.markers) _ (fixed ℕ) _ q8 (@Transfer.tr_std q5 Type ℕ) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Rack) q10 :)
      have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → Rack) (q22 : Rep q20 rack q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q21
        (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.slots ρ.2) _ (fixed ℕ) _ q23 (@Transfer.tr_std q20 Type ℕ) :); (Transfer.doneBase q20 _ q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Rack) q25 :)
      let q32 := GermKit.U.standard Type
      have q41 := fun (q34 : ShelfModel.Stage) => have q39 := (fun (q35 : ShelfModel.Sample → Rack) (q36 : Rep q34 rack q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q35
        (@Transfer.Prog.models_empty q34) q36 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.breadth) _ (fixed ℕ) _ q37 (@Transfer.tr_std q34 Type ℕ) :); (Transfer.doneBase q34 _ q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type Rack) q39 :)
      have q53 := fun (q46 : ShelfModel.Stage) => have q51 := (fun (q47 : ShelfModel.Sample → Rack) (q48 : Rep q46 rack q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q47
        (@Transfer.Prog.models_empty q46) q48 :); have q50 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.batch) _ (fixed ℕ) _ q49 (@Transfer.tr_std q46 Type ℕ) :); (Transfer.doneBase q46 _ q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type Rack) q51 :)
      let q60 := ProdObj Batch (fixed Bool)
      let q81 := Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q4 Transfer.Prog.empty rack
      have q86 := fun (q68 : ShelfModel.Stage) => have q84 := (fun (q69 : ShelfModel.Sample → Rack) (q70 : Rep q68 rack q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q69
        (@Transfer.Prog.models_empty q68) q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerCount _ (fun i =>
        (q69 i).markers) (@Transfer.Prog.models_empty q68) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q73 :); have q83 := (fun (q75 : Reidx q68) (q76 : (i : ShelfModel.Sample) → Fin (q69 (q75.run i)).markers)
        (q77 : Rep q75.stage k q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q69 (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q70 q75) :); have q79 := (Transfer.Prog.models_push _
        (fun ρ => Fin ρ.2.markers) Marker _ k _ q76 q78 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q78 :); have q82 := (@Transfer.Prog.fits q75.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin ρ.2.markers)
        (fun ρ => Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin ρ.2.markers) Marker q81 k) Col (fun i => ⟨⟨PUnit.unit, q69 (q75.run i)⟩, q76 i⟩) q79 q80 :);
        (Transfer.doneBase q75.stage _ q82 :) :); (Transfer.discharge _ _ Marker _ _ q74 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type Rack) q84 :)
      have q114 := fun (q88 : ShelfModel.Stage) => have q112 := (fun (q89 : ShelfModel.Sample → Rack) (q90 : Rep q88 rack q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q89
        (@Transfer.Prog.models_empty q88) q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q91 :); have q93 := (@Transfer.Prog.models_push q88 (PUnit.{1}) (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty slotCount (fun i => PUnit.unit) (fun i => Rack.slots (q89 i)) (@Transfer.Prog.models_empty q88) q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ BitSlot _ (fun i => Fin (Rack.slots (q89 i))) (@Transfer.Prog.models_empty q88) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ Mask _ (fun i =>
        Fin (q89 i).breadth) (@Transfer.Prog.models_empty q88) (@Transfer.Prog.rep_readType q88 _ _ _ _ (@Transfer.Prog.models_push q88 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q88) (@Transfer.Prog.rep_read q88 _ _ _ q81 _
        (Transfer.doneClose _ _ q41) _ q91))) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ Batch _ (fun i => Fin (q89 i).batch) (@Transfer.Prog.models_empty q88) (@Transfer.Prog.rep_readType q88 _ _ _ _
        (@Transfer.Prog.models_push q88 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q88) (@Transfer.Prog.rep_read q88 _ _ _ q81 _ (Transfer.doneClose _ _ q53) _ q91))) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q32 _ (fixed Bool) _ (fun i => Bool) q97 (@Transfer.tr_std q88 Type Bool) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ q60 _
        (fun i => Fin (q89 i).batch × Bool) q96 q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ (ProdObj Mask q60) _ (fun i => Fin
        (q89 i).breadth × Fin (q89 i).batch × Bool) q95 q101 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q102 :); have q111 := (fun (q104 : Reidx q88) (q105 : (i : ShelfModel.Sample) → Fin (Rack.slots (q89
        (q104.run i))) × Fin (q89 (q104.run i)).breadth × Fin (q89 (q104.run i)).batch × Bool) (q106 : Rep q104.stage b q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q89 (q104.run i))
        (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q90 q104) :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Fin
        (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit _ b _ q105 q107 q106 :); have q110 := (@Transfer.Prog.fits q104.stage ((ρ : (_ : PUnit.{1}) × Rack) × Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool)
        (fun ρ => Rack.Marker ρ.1.2 ⊕ Rack.Bit ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Fin (Rack.slots ρ.2) × Fin ρ.2.breadth × Fin ρ.2.batch × Bool) Bit q81 b) Col (fun i => ⟨⟨PUnit.unit, q89
        (q104.run i)⟩, q105 i⟩) q109 q108 :); (Transfer.doneBase q104.stage _ q110 :) :); (Transfer.discharge _ _ Bit _ _ q103 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 Type Rack) q112 :)
      have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerCount _ (fun i => (q2 i).markers) (@Transfer.Prog.models_empty q1) q14 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q122 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → Fin (q2 (q17.run i)).markers) (q19 : Rep q17.stage k q18) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q27) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ slotCount _ (fun i => Rack.slots (q2 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q29 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ BitSlot _ (fun i => Fin (Rack.slots (q2 (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) q31 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q28 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ maskCount _ (fun i => (q2
        (q17.run i)).breadth) (@Transfer.Prog.models_empty q17.stage) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ Mask _ (fun i => Fin (q2
        (q17.run i)).breadth) (@Transfer.Prog.models_empty q17.stage) q44 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q28 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ batchCount _ (fun i => (q2 (q17.run i)).batch) (@Transfer.Prog.models_empty q17.stage) q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q32 _ Batch _ (fun i => Fin (q2 (q17.run i)).batch) (@Transfer.Prog.models_empty q17.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ (fixed Bool) _ (fun i => Bool) q57
        (@Transfer.tr_std q17.stage Type Bool) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ q60 _ (fun i => Fin (q2
        (q17.run i)).batch × Bool) q45 q59 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q32 _ (ProdObj Mask q60) _ (fun i => Fin (q2
        (q17.run i)).breadth × Fin (q2 (q17.run i)).batch × Bool) q33 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q121 := (fun (q65 : Reidx q17.stage) (q66 : (i : ShelfModel.Sample) → Fin
        (Rack.slots (q2 (q17.run (q65.run i)))) × Fin (q2 (q17.run (q65.run i))).breadth × Fin (q2 (q17.run (q65.run i))).batch × Bool) (q67 : Rep q65.stage b q66) => have q87 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q86) _ (@Transfer.Prog.models_push _ _ _ _ q81 k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q17) q65))
        (@Rep.reidx _ _ _ k q18 q19 q65)) :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q114) _ (@Transfer.Prog.models_push _ _ _ _ q81 b _ q66 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q17) q65)) q67) :); have q116 := (Transfer.tr_eq _ _ (markCol k) (bitCol b) _ _ q87 q115 :); have q119 := (fun (q117 : ShelfModel.Sample) => q0 (q2 (q17.run
        (q65.run q117))) (q18 (q65.run q117)) (q66 q117) :); have q120 := (Transfer.finish _ _ (Transfer.tr_not _ _ q116) q119 :); (Transfer.doneBase q65.stage _ q120 :) :); (Transfer.discharge _ _ Bit _ _ q64 q121 :) :);
        (Transfer.discharge _ _ Marker _ _ q16 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q123 :)
      exact Transfer.doneClose _ _ q125); clear k b; intro capture k b); simp

theorem row_card : hcard Row = levelCount * (2 * copyCount) := by
  (suffices q0 : ∀ (capture : Rack), Nat.card (Fin capture.levels × Bool × Fin capture.copies) = capture.levels * (Nat.cast (nat_lit 2) * capture.copies) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Rack) (q6 : Rep q4 rack q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q5
        (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.levels) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Rack) q9 :)
      have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → Rack) (q20 : Rep q18 rack q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q19
        (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.copies) _ (fixed ℕ) _ q21 (@Transfer.tr_std q18 Type ℕ) :); (Transfer.doneBase q18 _ q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Rack) q23 :)
      have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q36 := @instMulHy._proof_1 ℕ instMulNat levelCount (2 * copyCount)
      have q44 := fun (q1 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
        have q42 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q13 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Level _ (fun i => Fin (q2 i).levels)
        (@Transfer.Prog.models_empty q1) q15 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q12 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 i).copies)
        (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Copy _ (fun i => Fin
        (q2 i).copies) q17 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (fixed Bool) Copy) _ (fun i =>
        Bool × Fin (q2 i).copies) q16 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Row _ (fun i => Fin
        (q2 i).levels × Bool × Fin (q2 i).copies) (@Transfer.Prog.models_empty q1) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Row) _ q33 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat 2 copyCount) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q26) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * copyCount) _ (fun i => Nat.cast 2 * (q2 i).copies) q14 q37 :); have q39 := (Transfer.tr_eq _ _ (hcard Row) _ _ _ q34
        (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q38) :); have q41 := (Transfer.finish _ _ q39 (fun (q40 : ShelfModel.Sample) => q0 (q2 q40)) :); (Transfer.doneBase q1 _ q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q42 :)
      exact Transfer.doneClose _ _ q44); intro capture)
  simp

theorem col_card : hcard Col = markerCount + slotCount * (maskCount * (batchCount * 2)) := by
  (suffices q0 : ∀ (capture : Rack), Nat.card (Rack.Col capture) = capture.markers + Rack.slots capture * (capture.breadth * (capture.batch * Nat.cast (nat_lit 2))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Rack
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q10 := batchCount * 2
      let q11 := maskCount * q10
      let q12 := slotCount * q11
      have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → Rack) (q15 : Rep q13 rack q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q14
        (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.markers) _ (fixed ℕ) _ q16 (@Transfer.tr_std q13 Type ℕ) :); (Transfer.doneBase q13 _ q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Rack) q18 :)
      have q30 := fun (q23 : ShelfModel.Stage) => have q28 := (fun (q24 : ShelfModel.Sample → Rack) (q25 : Rep q23 rack q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q24
        (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.slots ρ.2) _ (fixed ℕ) _ q26 (@Transfer.tr_std q23 Type ℕ) :); (Transfer.doneBase q23 _ q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Rack) q28 :)
      have q40 := fun (q33 : ShelfModel.Stage) => have q38 := (fun (q34 : ShelfModel.Sample → Rack) (q35 : Rep q33 rack q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q34
        (@Transfer.Prog.models_empty q33) q35 :); have q37 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.breadth) _ (fixed ℕ) _ q36 (@Transfer.tr_std q33 Type ℕ) :); (Transfer.doneBase q33 _ q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type Rack) q38 :)
      have q50 := fun (q43 : ShelfModel.Stage) => have q48 := (fun (q44 : ShelfModel.Sample → Rack) (q45 : Rep q43 rack q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q44
        (@Transfer.Prog.models_empty q43) q45 :); have q47 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.batch) _ (fixed ℕ) _ q46 (@Transfer.tr_std q43 Type ℕ) :); (Transfer.doneBase q43 _ q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type Rack) q48 :)
      have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Col) _ q7 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q5 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ markerCount _ (fun i => (q2 i).markers) (@Transfer.Prog.models_empty q1) q21 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q5 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ slotCount _ (fun i => Rack.slots (q2 i)) (@Transfer.Prog.models_empty q1) q31 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q5 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ maskCount _ (fun i => (q2 i).breadth) (@Transfer.Prog.models_empty q1) q41 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q5 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ batchCount _ (fun i => (q2 i).batch) (@Transfer.Prog.models_empty q1) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q52 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat batchCount 2) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => (q2 i).batch * Nat.cast 2) q42 q54 :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat maskCount q10) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i =>
        (q2 i).breadth * ((q2 i).batch * Nat.cast 2)) q32 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat slotCount q11) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q12 _ (fun i => Rack.slots (q2 i) * ((q2 i).breadth * ((q2 i).batch * Nat.cast 2))) q22 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat markerCount q12) _ q59 :);
        have q62 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hcard Col) _ _ _ q8 q60) (fun (q61 : ShelfModel.Sample) => q0 (q2 q61)) :); (Transfer.doneBase q1 _ q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q63 :)
      exact Transfer.doneClose _ _ q65); intro capture)
  simp

theorem row_card_bound : (hcard Row : ℝˢ) < Q 451 := by
  rw [row_card, hnatCast_mul, hnatCast_mul]
  norm_num
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast levelCount
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : (Hy ℝ) := 2 * hnatCast copyCount
   let q5 := q2 * q4
   let q6 := Q 451
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   have q11 := fun (q7 : Tropic.Good q9 false false (Tropic.Step.one q9)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
   let q17 := Q 200
   let q18 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Step.one q9) (Tropic.fork q9 1 (fun h => q6) fun h => q2)) (Tropic.fork q9 3 (fun h => q4) (Tropic.fork q9 4
                                      (fun h => q5) fun h => Tropic.Step.cost q9 q17))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q17) (Tropic.fork q9 7 (fun h => Tropic.Step.cost q9 (Q 450)) fun h => Q 450)) (Tropic.fork q9 10
     (Tropic.fork q9 9 (fun h => Tropic.Op.sub q9 q6 q5) fun h => Tropic.Op.sub q9 q2 q17) (Tropic.fork q9 11 (fun h => hnatCast copyCount) fun h => Tropic.Op.sub q9 (hnatCast copyCount) (Q 450)))) }
   have q19 := Tropic.spot_intro q9 q18 9 (Tropic.Op.sub q9 q6 q5) 19 rfl rfl
   have q25 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 450) 451 rfl)
   have q26 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 450) q6 (Tropic.Step.one q9)) (@Iff.refl _) q25
   let q27 := Tropic.Step.two q9
   have q32 := Tropic.spot_intro q9 q18 5 (Tropic.Step.cost q9 q17) 19 rfl rfl
   have q35 := fun (q33 : Tropic.Good q9 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q9 true true q17) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q17 true q33)
   have q36 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Q 450) q17)
   have q37 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q9 q18 6 q17 19 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q9 q17) q35 q36
   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q18 _ q17 _ (@Tropic.spot_intro q9 q18 5 _ 19 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q17 (@Tropic.Mag.rootMark q9 _))) _ q37
   have q39 := Tropic.spot_intro q9 q18 7 (Tropic.Step.cost q9 (Q 450)) 19 rfl rfl
   have q40 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 200) 450 rfl)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q9 q17 (Q 450) (Tropic.Step.one q9)) (@Iff.refl _) q40
   have q42 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q9 q18 8 (Q 450) 19 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q9 (Q 450)) (Tropic.Step.cmp_z _ _ _ _ q41) q36
   have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q18 _ _ _ (@Tropic.spot_intro q9 q18 7 _ 19 rfl rfl) (@Tropic.Mag.leftMark q9 _ _ q17 (@Tropic.Mag.rootMark q9 _))) _ q42
   have q46 := Tropic.spot_intro q9 q18 10 (Tropic.Op.sub q9 q2 q17) 19 rfl rfl
   have q47 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q2 q17) levelCount_cast)
   have q61 := Tropic.spot_intro q9 q18 11 (hnatCast copyCount) 19 rfl rfl
   have q62 := Tropic.Op.scaleMul q9 2 (hnatCast copyCount) q4 1 2 rfl (Tropic.Op.castRow q9 2)
   have q63 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 3 q4 19 rfl rfl) _ _ q61 _ _ q62
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q63) _ (@Tropic.Lin.rzTimes q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 12 _ 19 rfl rfl) _ _ (Tropic.spot_intro q9 q18 8 (Q 450) 19 rfl rfl) _ _ q61
     (@Tropic.Op.subRow q9 _ _)) 2)
   have q67 := Tropic.spot_intro q9 q18 12 (Tropic.Op.sub q9 (hnatCast copyCount) (Q 450)) 19 rfl rfl
   have q68 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ _) copyCount_cast)
   have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q67 q68) 2
   have q83 := Tropic.spot_intro q9 q18 0 (Tropic.Step.one q9) 19 rfl rfl
   have q84 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))))) 19 rfl rfl
   have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ q83 _ _ (Tropic.spot_intro q9 q18 8 (Q 450) 19 rfl rfl) q41 q11 _ (@Tropic.Mag.plus q9 q18 _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofOne q9 q18 _ q83)) _ q43)
     (@Tropic.checked q9 q18 _ 19 rfl rfl)
   have q88 := fun (q1 : ¬q5 < q6) => have q15 := (fun (q13 : ¬Tropic.Op.le q9 q6 q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q9 q5 q6) q13) :); have q16 := (@Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q6 q5))
     (Tropic.Op.leSub q9 q6 q5) (Classical.byContradiction q15) :); have q23 := (fun (q12 : ¬Tropic.Promo q9 true q6 q5) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
     (@Tropic.Lin.ofNotPromo q9 _ q6 _ q5 _ (@Tropic.spot_intro q9 _ 4 q5 19 rfl rfl) q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 q16) :); have q21 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q9 _ _ q6 _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 9 _ 19 rfl rfl) q5 _ (@Tropic.spot_intro q9 _ 4 q5 19 rfl rfl) q6 _ (@Tropic.spot_intro q9 _ 1 q6 19 rfl rfl) (@Tropic.Op.subRow q9 q6 q5))) _ q20 :);
     (Tropic.Lin.finish q9 q18 true q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q9 _ 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) q21 0
     (@Tropic.checked q9 q18 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q6) (@And.left _ _ (@Q_large _))) :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :);
     have q28 := (Tropic.Step.cmp_link _ q27 _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26) :); have q29 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q18 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q4 19 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 4 q5 19 rfl rfl) (@Eq.refl (Hy ℝ) q5) q28 :); have q30 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Q 450) q17) _ q29 :); have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _
     (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 _ 19 rfl rfl))) _ q30 :); have q53 := (fun (q50 : Tropic.Good q9 true true q2) => have q51 := (Tropic.Step.sign_zero q9 q2 (trop_hnatCast levelCount) q50 :);
     (Tropic.Step.cmp_link _ q27 _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.prod_left q9 q2 q4 q5 rfl q51) :) :); have q55 := (fun (q44 : ¬Tropic.Cmp q9 q27 q2 q17) => have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q18 6 q17 19 rfl rfl) q44 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q46 q47) :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q2 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 10 _ 19 rfl rfl) q17 _
     (Tropic.spot_intro q9 q18 6 q17 19 rfl rfl) q2 _ (Tropic.spot_intro q9 q18 2 q2 19 rfl rfl) (@Tropic.Op.subRow q9 q2 q17))) _ q48 :); (Tropic.Lin.finish q9 q18 true q2 true (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.spot_intro q9 q18 2 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) q49 0 (@Tropic.checked q9 q18 _ 19 rfl rfl) q53 :) :); have q58 := (fun
     (q56 : Tropic.Good q9 false false q2) => Tropic.Step.cmp_link _ q27 _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.prod_left q9 q2 q4 q5 rfl q56) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 2 q2 19 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q17 19 rfl rfl) (Classical.byContradiction q55) q58 q36 :); have q74 := (fun (q71 : Tropic.Good q9 true true q4) =>
     have q72 := (Tropic.Step.prod_sign q9 q2 q4 q5 rfl false true (trop_hnatCast levelCount) q71 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q23) q72 :) :); have q76 := (fun (q60 : ¬Tropic.Cmp q9 q27 q4 (Q 450)) =>
     have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 8 (Q 450) 19 rfl rfl) q60 :); have q66 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q65 2 :);
     have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q64) _ (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) :); (Tropic.Lin.finish q9 q18 true q4 true (Tropic.Pack.spot (Nat.pow 19 3))
     (Tropic.spot_intro q9 q18 3 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 19 11)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) 2))) q70 0 (@Tropic.checked q9 q18 _ 19 rfl rfl) q74 :) :); have q79 := (fun
     (q77 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_link _ q27 _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.prod_right q9 q2 q4 q5 rfl q77) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q18 3 q4 19 rfl rfl) _ _ (Tropic.spot_intro q9 q18 8 (Q 450) 19 rfl rfl) (Classical.byContradiction q76) q79 q36 :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ q27 q6 _
     (@Tropic.spot_intro q9 q18 1 q6 19 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 4 q5 19 rfl rfl) q24 (Tropic.Step.cmp_z _ _ _ _ q26) q36) _ (Tropic.Mag.plus _ _ _ _ q59 _ q80) :); have q82 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q31 _ q38) _ (Tropic.Mag.plus _ _ _ _ q43 _ q81) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q83 _ _ (Tropic.spot_intro q9 q18 1 q6 19 rfl rfl) q26 q11 _ q82 q84 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q86) :)
   exact Classical.byContradiction q88)

set_option maxHeartbeats 4000000 in
theorem col_card_bound : (hcard Col : ℝˢ) < Q 501 := by
  rw [col_card, hnatCast_add]
  simp only [hnatCast_mul]
  norm_num
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast slotCount
   let q3 : (Hy ℝ) := hnatCast maskCount
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : (Hy ℝ) := hnatCast batchCount * 2
   let q6 := q3 * q5
   let q7 := q2 * q6
   let q8 := hnatCast markerCount + q7
   let q9 := Q 501
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   have q15 := fun (q10 : Tropic.Good q12 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
   have q16 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 500 rfl)
   let q17 := Q 0
   let q18 := Q 500
   have q19 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q18 q13) (@Iff.refl _) q16
   let q20 : (Tropic.Basis q12) := { base := 4139, env := Tropic.fork q12 11 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q13) (Tropic.fork q12 1 (fun h => q9) fun h => q18)) (Tropic.fork q12 3 (fun h => q18 ^ 1000)
                                       (Tropic.fork q12 4 (fun h => Tropic.Step.cost q12 q18) fun h => hnatCast markerCount))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q7) (Tropic.fork q12 7 (fun h => q8) fun h =>
                                       Tropic.Op.sub q12 q9 q8)) (Tropic.fork q12 9 (fun h => Tropic.Op.sub q12 (hnatCast markerCount) (q18 ^ 1000)) (Tropic.fork q12 10 (fun h => Tropic.Op.sub q12 q3 (q18 ^ 5)) fun h => q18 ^ 5))))
                                       (Tropic.fork q12 17 (Tropic.fork q12 14 (Tropic.fork q12 12 (fun h => q3) (Tropic.fork q12 13 (fun h => q5) fun h => hnatCast batchCount)) (Tropic.fork q12 15 (fun h => Tropic.Op.sub q12
     (hnatCast batchCount) q18) (Tropic.fork q12 16 (fun h => q6) fun h => q2))) (Tropic.fork q12 20 (Tropic.fork q12 18 (fun h => 2) (Tropic.fork q12 19 (fun h => 2 * W) fun h => U ^ 1024)) (Tropic.fork q12 22 (Tropic.fork q12 21 (fun h =>
     2 * W + 2) fun h => Tropic.Op.sub q12 q2 (2 * W + 2)) (Tropic.fork q12 23 (fun h => q17) fun h => Tropic.Step.cost q12 q17)))) }
   have q21 := Tropic.spot_intro q12 q20 3 (q18 ^ 1000) 4139 rfl rfl
   have q22 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) _ _ q21 _ (@Eq.refl (Hy ℝ) (q18 ^ 1000)) (Tropic.Step.cmp_z _ _ _ _ q19)
   have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 0 q13 4139 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q18 _ q22)
   have q24 := Tropic.spot_intro q12 q20 4 (Tropic.Step.cost q12 q18) 4139 rfl rfl
   have q25 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.rootMark q12 q18)
   let q27 := Tropic.Step.two q12
   have q28 := Tropic.spot_intro q12 q20 5 (hnatCast markerCount) 4139 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ (Tropic.spot_intro q12 q20 6 q7 4139 rfl rfl) _ _ (Tropic.spot_intro q12 q20 7 q8 4139 rfl rfl) rfl
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzPlus q12 q20 _ (@Tropic.Lin.radd q12 q20 _ _ (@Tropic.spot_intro q12 q20 8 _ 4139 rfl rfl) q8 _ (Tropic.spot_intro q12 q20 7 q8 4139 rfl rfl) q9 _
     (Tropic.spot_intro q12 q20 1 q9 4139 rfl rfl) (@Tropic.Op.subRow q12 q9 q8)) _ (@Tropic.Lin.radd q12 q20 _ _ (@Tropic.spot_intro q12 q20 9 _ 4139 rfl rfl) _ _ q21 _ _ q28 (@Tropic.Op.subRow q12 _ _)))
   have q33 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 500) 501 rfl)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q12 q18 q9 q13) (@Iff.refl _) q33
   let q38 := Tropic.Mag.join q12 q18 q17
   have q41 := Tropic.spot_intro q12 q20 20 (U ^ 1024) 4139 rfl rfl
   have q44 := fun (q42 : Tropic.Good q12 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q12 true true q17) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q12 q17 true q42)
   have q45 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q12 q20 23 q17 4139 rfl rfl) _ _ q41 _ rfl q44
   have q46 := Tropic.spot_intro q12 q20 24 (Tropic.Step.cost q12 q17) 4139 rfl rfl
   have q47 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q38)
   have q48 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q46 q47) 1024
   have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q20 q38 _ (@Tropic.Mag.ofPow q12 q20 q18 _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) _ _ (@Tropic.spot_intro q12 q20 11 _ 4139 rfl rfl) 5 rfl
     (Tropic.Step.cmp_z _ _ _ _ q19))) _ q48
   have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q45) _ q49
   have q51 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q38)
   have q52 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q24 q51) 6
   have q53 := Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.times q12 q20 q38 _ (@Tropic.Mag.weak q12 q20 q38 q27 q18 _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) _ _ q24 (@Tropic.Step.cost_lb q12 q18) (Tropic.Step.cmp_z _ _ _ _ q19)
     (@Tropic.Mag.twoMark q12 q38)) 6)
   have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q20 q38 _ (@Tropic.Mag.weak q12 q20 q38 q27 q17 _ (Tropic.spot_intro q12 q20 23 q17 4139 rfl rfl) _ _ q46 (@Tropic.Step.cost_lb q12 q17) q44
     (@Tropic.Mag.twoMark q12 q38)) 1024) _ q53
   have q57 := Tropic.spot_intro q12 q20 19 (2 * W) 4139 rfl rfl
   have q58 := Tropic.Op.scaleMul q12 2 (U ^ 1024) (2 * W) 1 2 rfl (Tropic.Op.castRow q12 2)
   have q59 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q57 _ _ q41 _ _ q58)
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q20 _ (@Tropic.Lin.rscale q12 q20 _ _ (@Tropic.spot_intro q12 q20 18 _ 4139 rfl rfl) q13 _ (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl) 1 2 (@Tropic.Op.castRow q12 2))) _ q59
   have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzPlus q12 q20 _ (@Tropic.Lin.radd q12 q20 _ _ q57 _ _ (@Tropic.spot_intro q12 q20 18 _ 4139 rfl rfl) _ _ (@Tropic.spot_intro q12 q20 21 _ 4139 rfl rfl) rfl) _
     (@Tropic.Lin.radd q12 q20 _ _ (@Tropic.spot_intro q12 q20 22 _ 4139 rfl rfl) _ _ (@Tropic.spot_intro q12 q20 21 _ 4139 rfl rfl) q2 _ (Tropic.spot_intro q12 q20 17 q2 4139 rfl rfl) (@Tropic.Op.subRow q12 q2 _)))
   have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q20 q18 _ (@Tropic.Mag.ofPow q12 q20 q18 _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) _ _ (@Tropic.spot_intro q12 q20 11 _ 4139 rfl rfl) 5 rfl
     (Tropic.Step.cmp_z _ _ _ _ q19))) _ (Tropic.Mag.times _ _ _ _ q25 6)
   have q71 := Tropic.spot_intro q12 q20 11 (q18 ^ 5) 4139 rfl rfl
   have q73 := Tropic.spot_intro q12 q20 10 (Tropic.Op.sub q12 q3 (q18 ^ 5)) 4139 rfl rfl
   have q74 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q3 _) maskCount_cast)
   have q90 := Tropic.spot_intro q12 q20 14 (hnatCast batchCount) 4139 rfl rfl
   have q91 := Tropic.Op.flipMul q12 (hnatCast batchCount) 2 q5 rfl
   have q92 := Tropic.Op.scaleMul _ _ _ _ _ _ q91 (Tropic.Op.castRow q12 2)
   have q93 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q20 13 q5 4139 rfl rfl) _ _ q90 _ _ q92
   have q94 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q93) _ (@Tropic.Lin.rzTimes q12 q20 _ (@Tropic.Lin.radd q12 q20 _ _ (@Tropic.spot_intro q12 q20 15 _ 4139 rfl rfl) q18 _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) _ _ q90
     (@Tropic.Op.subRow q12 _ q18)) 2)
   have q97 := Tropic.spot_intro q12 q20 15 (Tropic.Op.sub q12 (hnatCast batchCount) q18) 4139 rfl rfl
   have q98 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 _ q18) batchCount_cast)
   have q99 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 15))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q97 q98) 2
   have q120 := Tropic.spot_intro q12 q20 22 (Tropic.Op.sub q12 q2 (2 * W + 2)) 4139 rfl rfl
   have q121 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q2 _) slotCount_cast)
   have q132 := Tropic.checked q12 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 4139 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 12)) (Tropic.Pack.spot (Nat.pow 4139 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 16)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 17)) (Tropic.Pack.spot (Nat.pow 4139 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 4139 23)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4139 2)) 5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 11))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 24))) 1024)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 24)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4139 23)))) 1024) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 4))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4139 2)))) 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 20))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 12)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 4139 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 13))))))))) 4139 rfl rfl
   have q134 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl)
   have q135 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q134) _ (@Tropic.Mag.plus q12 q20 q38 _ (Tropic.Mag.marked _ _ _ _ _ q24 q51) _ (@Tropic.Mag.weak q12 q20 q38 q27 q18 _
     (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) _ _ q24 (@Tropic.Step.cost_lb q12 q18) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.twoMark q12 q38)))
   have q136 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl) _ _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) q19 q15 _ q135 (@Tropic.checked q12 q20 _ 4139 rfl rfl)
   have q138 := fun (q31 : Tropic.Promo q12 true q9 q7) => have q36 := (fun (q32 : Tropic.Good q12 false false q6) => Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34)
     (Tropic.Step.prod_right q12 q2 q6 q7 rfl q32) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q20 12 q3 4139 rfl rfl) _ _ (Tropic.spot_intro q12 q20 13 q5 4139 rfl rfl) _ _
     (Tropic.spot_intro q12 q20 16 q6 4139 rfl rfl) rfl q36 :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q37) _ (@Tropic.Mag.ofUnit q12 q20 q38 _ (@Tropic.Mag.ofMul q12 q20 q2 _
     (@Tropic.spot_intro q12 q20 17 q2 4139 rfl rfl) q6 _ (Tropic.spot_intro q12 q20 16 q6 4139 rfl rfl) q7 _ (Tropic.spot_intro q12 q20 6 q7 4139 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q27 q9 q7 (Tropic.Step.promo_cmp _ _ _ _ q31)
     (Tropic.Step.cmp_z _ _ _ _ q34)))) :); have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q20 _ _ (@Tropic.Mag.ofOne q12 q20 _ (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl))) _ q39 :);
     have q55 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q12 q20 1 q9 4139 rfl rfl) _ _ (Tropic.spot_intro q12 q20 6 q7 4139 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34)
     (Tropic.Mag.twoMark q12 q38) :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q20 q18 _ q37) _ (@Tropic.Mag.ofUnit q12 q20 q18 _ (@Tropic.Mag.ofMul q12 q20 q2 _ (Tropic.spot_intro q12 q20 17 q2 4139 rfl rfl) q6 _
     (Tropic.spot_intro q12 q20 16 q6 4139 rfl rfl) q7 _ (Tropic.spot_intro q12 q20 6 q7 4139 rfl rfl) rfl (@Tropic.Step.cmp_link q12 q27 q9 q7 (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34)))) :);
     have q65 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q12 q20 1 q9 4139 rfl rfl) _ _ (Tropic.spot_intro q12 q20 6 q7 4139 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34)
     (Tropic.Mag.twoMark q12 q18) :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q20 q18 _ (@Tropic.Mag.weak q12 q20 q18 q27 q18 _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) _ _ q24 (@Tropic.Step.cost_lb q12 q18)
     (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.twoMark q12 q18)) 6) _ q65 :); have q69 := (fun (q67 : Tropic.Good q12 false false q2) => Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34)
     (Tropic.Step.prod_left q12 q2 q6 q7 rfl q67) :); have q81 := (fun (q77 : Tropic.Good q12 true true q3) => have q78 := (Tropic.Step.sign_zero q12 q3 (trop_hnatCast maskCount) q77 :); have q79 := (Tropic.Step.prod_right q12 q2 q6 q7 rfl
     (Tropic.Step.prod_left q12 q3 q5 q6 rfl q78) :); (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34) q79 :) :); have q83 := (fun (q72 : ¬Tropic.Cmp q12 q27 q3 (q18 ^ 5)) =>
     have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q71 q72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 10)))
     (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q73 q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q20 _ q3 _ (@Tropic.Lin.radd q12 q20 _ _ (@Tropic.spot_intro q12 q20 10 _ 4139 rfl rfl) _ _ q71 q3 _
     (Tropic.spot_intro q12 q20 12 q3 4139 rfl rfl) (@Tropic.Op.subRow q12 q3 _))) _ q75 :); (Tropic.Lin.finish q12 q20 true q3 true (Tropic.Pack.spot (Nat.pow 4139 12)) (Tropic.spot_intro q12 q20 12 q3 4139 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 10)) (Tropic.Pack.spot (Nat.pow 4139 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4139 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 10))))) q76 0 (@Tropic.checked q12 q20 _ 4139 rfl rfl) q81 :) :); have q87 := (fun (q84 : Tropic.Good q12 false false q3) =>
     have q85 := (Tropic.Step.prod_right q12 q2 q6 q7 rfl (Tropic.Step.prod_left q12 q3 q5 q6 rfl q84) :); (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34) q85 :) :);
     have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q20 12 q3 4139 rfl rfl) _ _ q71 (Classical.byContradiction q83) q87 (Tropic.Mag.twoMark q12 q18) :); have q104 := (fun (q101 : Tropic.Good q12 true true q5) =>
     have q102 := (Tropic.Step.prod_sign q12 q3 q5 q6 rfl false true (trop_hnatCast maskCount) q101 :); have q103 := (Tropic.Step.prod_sign q12 q2 q6 q7 rfl false true (trop_hnatCast slotCount) q102 :);
     (Tropic.Step.promo_sign _ _ _ _ q31 q103 :) :); have q106 := (fun (q89 : ¬Tropic.Cmp q12 q27 q5 q18) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) q89 :);
     have q96 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 2))) q95 2 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q94) _ (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) :);
     (Tropic.Lin.finish q12 q20 true q5 true (Tropic.Pack.spot (Nat.pow 4139 13)) (Tropic.spot_intro q12 q20 13 q5 4139 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 4139 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4139 14)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 15)) (Tropic.Pack.spot (Nat.pow 4139 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 14)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4139 15))) 2))) q100 0 (@Tropic.checked q12 q20 _ 4139 rfl rfl) q104 :) :); have q110 := (fun (q107 : Tropic.Good q12 false false q5) => have q108 := (Tropic.Step.prod_right q12 q2 q6 q7 rfl
     (Tropic.Step.prod_right q12 q3 q5 q6 rfl q107) :); (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34) q108 :) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q20 13 q5 4139 rfl rfl) _ _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) (Classical.byContradiction q106) q110 (Tropic.Mag.twoMark q12 q18) :); have q115 := (fun (q62 : Tropic.Cmp q12 q27 q2 q13) =>
     have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q20 17 q2 4139 rfl rfl) _ _ (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl) q62 q69 (Tropic.Mag.twoMark q12 q18) :); have q112 := (Tropic.Mag.plus _ _ _ _ q70 _
     (Tropic.Mag.plus _ _ _ _ q88 _ q111) :); have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q63 _ q64) _ (Tropic.Mag.plus _ _ _ _ q66 _ q112) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl) _ _ (Tropic.spot_intro q12 q20 1 q9 4139 rfl rfl) q34 q15 _ q113 (@Tropic.checked q12 q20 _ 4139 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :) :);
     have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl) q115 :); have q117 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 0))) q116 2 :);
     have q118 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q61) _ q117 :); have q126 := (fun (q123 : Tropic.Good q12 true true q2) => have q124 := (Tropic.Step.sign_zero q12 q2 (trop_hnatCast slotCount) q123 :);
     (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.prod_left q12 q2 q6 q7 rfl q124) :) :); have q128 := (fun (q56 : ¬Tropic.Cmp q12 q27 q2 (U ^ 1024)) =>
     have q119 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 20))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q41 q56) 2 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ q119 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4139 22))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q120 q121) :); (Tropic.Lin.finish q12 q20 true q2 true (Tropic.Pack.spot (Nat.pow 4139 17)) (Tropic.spot_intro q12 q20 17 q2 4139 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4139 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4139 0)) 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4139 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4139 20)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 4139 19)) (Tropic.Pack.spot (Nat.pow 4139 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 22)) (Tropic.Pack.spot (Nat.pow 4139 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 17)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 20))) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 22))))) (Tropic.Lin.plus _ _ _ _ _ q118 _ q122) 0 (@Tropic.checked q12 q20 _ 4139 rfl rfl) q126 :) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q20 17 q2 4139 rfl rfl) _ _ q41 (Classical.byContradiction q128) q69 (Tropic.Mag.twoMark q12 q38) :); have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q129) _ (@Tropic.Mag.plus q12 q20 q38 _
     (@Tropic.Mag.weak q12 q20 q38 q27 q3 _ (Tropic.spot_intro q12 q20 12 q3 4139 rfl rfl) _ _ q71 (Classical.byContradiction q83) q87 (Tropic.Mag.twoMark q12 q38)) _ (@Tropic.Mag.weak q12 q20 q38 q27 q5 _
     (Tropic.spot_intro q12 q20 13 q5 4139 rfl rfl) q18 _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) (Classical.byContradiction q106) q110 (Tropic.Mag.twoMark q12 q38))) :); have q131 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q40 _ q50) _ (Tropic.Mag.plus _ _ _ _ q54 _ q130) :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl) _ _
     (Tropic.spot_intro q12 q20 1 q9 4139 rfl rfl) q34 q15 _ q131 q132 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q136) :)
   have q139 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q20 6 q7 4139 rfl rfl) q138
   have q140 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 6))) q139
   have q146 := Tropic.spot_intro q12 q20 9 (Tropic.Op.sub q12 (hnatCast markerCount) (q18 ^ 1000)) 4139 rfl rfl
   have q147 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 _ _) markerCount_cast)
   have q155 := Tropic.checked q12 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 0))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4139 2)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 4))) 1000)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 2)))) 1000) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 3)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 4139 1)))))))) 4139 rfl rfl
   have q157 := fun (q1 : ¬q8 < q9) => have q143 := (fun (q141 : ¬Tropic.Op.le q12 q9 q8) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q12 q8 q9) q141) :); have q144 := (@Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q9 q8))
     (Tropic.Op.leSub q12 q9 q8) (Classical.byContradiction q143) :); have q145 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q12 q20 8 _ 4139 rfl rfl) q144 :); have q151 := (fun (q26 : ¬Tropic.Cmp q12 q27 q9 (q18 ^ 1000)) =>
     have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 9)))
     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q146 q147) :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 8))) q145 _ q148 :); (Tropic.Lin.finish q12 q20 true q9 true (Tropic.Pack.spot (Nat.pow 4139 1))
     (Tropic.spot_intro q12 q20 1 q9 4139 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 5)) (Tropic.Pack.spot (Nat.pow 4139 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 4139 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 8)) (Tropic.Pack.spot (Nat.pow 4139 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 1))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4139 9)) (Tropic.Pack.spot (Nat.pow 4139 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 6))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4139 9))))))
     (Tropic.Lin.plus _ _ _ _ _ q140 _ q149) 0 (@Tropic.checked q12 q20 _ 4139 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 _ q9) (@And.left _ _ (@Q_large _))) :) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q20 1 q9 4139 rfl rfl) _ _ q21 (Classical.byContradiction q151) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q12 q18) :); have q153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q20 q18 _
     (@Tropic.Mag.weak q12 q20 q18 _ q18 _ (Tropic.spot_intro q12 q20 2 q18 4139 rfl rfl) _ _ q24 (@Tropic.Step.cost_lb q12 q18) (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.twoMark q12 q18)) 1000) _ q152 :);
     have q154 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 1000) _ q153 :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q20 0 q13 4139 rfl rfl) _ _
     (Tropic.spot_intro q12 q20 1 q9 4139 rfl rfl) q34 q15 _ (Tropic.Mag.plus _ _ _ _ q23 _ q154) q155 :); (Tropic.Mag.finish _ _ q156 :)
   exact Classical.byContradiction q157)

theorem levelCount_pos : 0 < levelCount := by rw [levelCount_eq]; exact QN_pos _
theorem copyCount_pos : 0 < copyCount := by rw [copyCount_eq]; exact QN_pos _
theorem markerCount_pos : 0 < markerCount := by rw [markerCount_eq]; exact powerN_pos ..
theorem slotCount_pos : 0 < slotCount := by rw [slotCount_eq]; (suffices q0 : ∀ (capture : Rack), 0 < Nat.cast 2 * capture.width + Nat.cast 2 from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   let q6 := 2 * widthCount
                                                                   have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Rack) (q10 : Rep q8 rack q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Rack) (fixed Rack) _ rack _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.width) _ (fixed ℕ) _ q11
                                                                     (@Transfer.tr_std q8 Type ℕ) :); (Transfer.doneBase q8 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Rack) q13 :)
                                                                   have q29 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                                     (@Transfer.tr_std q1 ℕ 0) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1)
                                                                     (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q27 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                     (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q16 :);
                                                                     have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ widthCount _ (fun i => (q2 i).width) q7 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@instMulHy._proof_1 ℕ instMulNat 2 widthCount) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.cast 2 * (q2 i).width)
                                                                     (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q20 (@Transfer.tr_std q1 ℕ
                                                                     (Nat.cast 2)) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q6 2) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                     (fixed ℕ) _ (q6 + 2) _ (fun i => Nat.cast 2 * (q2 i).width + Nat.cast 2) q4 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :);
                                                                     have q26 := (Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q27 :)
                                                                   exact Transfer.doneClose _ _ q29); intro capture); positivity
theorem batchCount_pos : 0 < batchCount := by rw [batchCount_eq]; exact QN_pos _
theorem maskCount_pos : 0 < maskCount := by rw [maskCount_eq]; exact powerN_pos ..

end OAI.NumberTheory.RankCircuits.Igneous

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

private theorem finTests {n : ℕˢ} (h : BelowHorizon n) : Testable (HFin n) := by
  rw [testable_iff_card]
  have e : hcard (HFin n) = n := by (suffices q0 : ∀ {n : ℕ}, Nat.card (Fin n) = n from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                          (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HFin n)) _ q6 :); have q9 := (Transfer.finish _ _
                                          (Transfer.tr_eq _ _ (hcard (HFin n)) _ _ _ q7 q3) (fun (q8 : ShelfModel.Sample) => @q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                        exact Transfer.doneClose _ _ q12); clear n h; intro n); simp
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (expJ 1000000) horizonH (Tropic.Step.one q4)) (@Iff.refl _) horizon_beyond
   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => hnatCast n)
     fun h => Tropic.Step.cost q4 (hnatCast n))) }) 1 horizonH 7 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => hnatCast n)
     fun h => Tropic.Step.cost q4 (hnatCast n))) }) 2 (Tropic.Step.cost q4 horizonH) 7 rfl rfl
   have q10 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast n) horizonH)
   have q11 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q8 _ _ q9 (Tropic.Step.cost_lb q4 horizonH) (Tropic.Step.cmp_z _ _ _ _ q7) q10
   have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q11
   have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q12
   have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => hnatCast n)
     fun h => Tropic.Step.cost q4 (hnatCast n))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
   have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast n) horizonH (Tropic.Step.one q4)) (Iff.refl (¬Grow (hnatCast n) horizonH 1)) h
   have q16 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => hnatCast n)
     fun h => Tropic.Step.cost q4 (hnatCast n))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
   have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q8 q15 q6 _ q13 q16
   have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => horizonH) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 horizonH) (Tropic.fork q4 3 (fun h => hnatCast n)
     fun h => Tropic.Step.cost q4 (hnatCast n))) }) 4 (Tropic.Step.cost q4 (hnatCast n)) 7 rfl rfl
   have q19 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (hnatCast n) horizonH)
   have q20 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.leftMark _ _ _ _ q19)
   have q26 := fun (q1 : ¬Grow horizonH (hnatCast n) 1) => have q21 := (Tropic.Step.cmp_z q4 horizonH (hnatCast n) (Tropic.Step.one q4) q1 :); have q22 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _
     (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q4 (hnatCast n)) q21 q10 :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _
     (Tropic.Mag.plus _ _ _ _ q20 _ q22) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q23 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q24) :)
   exact Classical.byContradiction q26)

instance : Testable Level := finTests (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hnatCast levelCount
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Tropic.Step.one q5
                                           let q8 := expJ 1000000
                                           have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 horizonH q6) (@Iff.refl _) horizon_beyond
                                           let q12 := Tropic.Step.two q5
                                           let q13 := Tropic.Step.cost q5 q2
                                           let q14 := Q 200
                                           let q15 := expU 1000000
                                           let q16 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q14))
                                                                              (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => q6) fun h => horizonH))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Q 1000000000000)
                                             (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q15)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q15) fun h => q8) (Tropic.fork q5 11 (fun h =>
                                             Tropic.Step.cost q5 q8) fun h => Tropic.Op.sub q5 q2 q14))) }
                                           have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl)
                                           have q18 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q17)
                                           have q21 := fun (q19 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q19)
                                           have q27 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 9 rfl rfl) q14 _
                                             (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q14)))
                                           have q29 := Tropic.spot_intro q5 q16 12 (Tropic.Op.sub q5 q2 q14) 9 rfl rfl
                                           have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) levelCount_cast)
                                           have q33 := fun (q26 : ¬Tropic.Cmp q5 q12 q14 q2) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q28 (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 q30) :);
                                             (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))
                                                (Tropic.Pack.spot (Nat.pow 9 12)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q5 q16 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q14) (@And.left _ _ (@Q_large _))) :)
                                           let q35 := Tropic.Step.zero q5
                                           have q37 := fun (q34 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q35 q14) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q5 q14 true q34)
                                           have q38 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q37
                                           have q39 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) (Tropic.Step.cost_lb q5 q2) q38 (Tropic.Mag.rootMark q5 q12)
                                           have q40 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Classical.byContradiction q33) q37 (Tropic.Mag.rootMark q5 q12)
                                           have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q14 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                           have q43 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                           have q46 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q15)
                                           have q48 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q15)
                                           have q49 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48)
                                           have q50 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q16 2 _ 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q49)
                                           have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) levelCount_cast)
                                           have q59 := fun (q56 : Tropic.Good q5 true true q2) => have q57 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast levelCount) q56 :);
                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q37 q57 :)
                                           have q61 := fun (q51 : ¬Tropic.Cmp q5 q12 q2 q14) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q51 :); have q54 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q53) :); have q55 := (Tropic.Lin.plus _ _ _ _ _
                                             (@Tropic.Lin.ofZero q5 q16 _ q2 _ (@Tropic.Lin.radd q5 q16 _ _ q29 q14 _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl)
                                             (@Tropic.Op.subRow q5 q2 q14))) _ q54 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))))) q55 0
                                                                                          (@Tropic.checked q5 q16 _ 9 rfl rfl) q59 :)
                                           have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) (Classical.byContradiction q61) q38 q46
                                           have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q16 _ q12 q14 _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 2 _ 9 rfl rfl)
                                             (@Tropic.Step.cost_lb q5 q14) q37 q46) _ q62
                                           have q67 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                                           have q69 := Tropic.spot_intro q5 q16 6 (Q 1000000000000) 9 rfl rfl
                                           have q70 := @Nat.le_of_ble_eq_true (Nat.succ 200) 1000000000000 rfl
                                           have q71 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q70)
                                           have q72 := Tropic.Mag.weak _ _ _ q12 _ _ q69 _ _ (@Tropic.spot_intro q5 q16 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q71) q46
                                           have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48))) _ q72
                                           have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q73
                                           have q75 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 6))))))) 9 rfl rfl
                                           have q79 := fun (q77 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q35 q15) (@And.left _ _ (@expU_large _))
                                             (Tropic.Step.of_zero q5 q15 true q77)
                                           have q80 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 8 q15 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q15) q79 q46
                                           have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q15 _ (@Tropic.spot_intro q5 q16 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q15 q48)) _ q80
                                           have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q81
                                           have q87 := fun (q85 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q35 q8) (@And.left _ _ (@expJ_large _))
                                             (Tropic.Step.of_zero q5 q8 true q85)
                                           have q88 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 10 q8 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 11 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q8) q87 q46
                                           have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q8 _ (@Tropic.spot_intro q5 q16 11 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 q14 q49)) _ q88
                                           have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q89
                                           have q93 := fun (q1 : ¬BelowHorizon q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q45 := (fun (q11 : Tropic.Cmp q5 q12 q13 q6) => have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) q11 q21 (Tropic.Mag.rootMark q5 q12) :); have q23 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (@Tropic.spot_intro q5 _ 0 q13 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q18 _ q22) (@Tropic.checked q5 q16 _ 9 rfl rfl) :); have q24 := (Tropic.Mag.marked _ _ _ _ _
                                             (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) q23 :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _
                                             (@Tropic.spot_intro q5 _ 4 q6 9 rfl rfl))) _ q24 :); have q41 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q42 q10 _ q41 q43 :); (Tropic.Mag.finish _ _ q44 :) :); have q47 := (Tropic.Mag.weak _ _ _ q12 _ _
                                             (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q21 q46 :); have q64 := (Tropic.Mag.plus _ _ _ _
                                             (Tropic.Mag.plus _ _ _ _ q47 _ q50) _ q63 :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 9 rfl rfl) _ q64 (@Tropic.checked q5 q16 _ 9 rfl rfl) :);
                                             have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 horizonH 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) (Classical.byContradiction q7)
                                             (Tropic.Step.cmp_z _ _ _ _ q9) q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _
                                             (Tropic.spot_intro q5 q16 5 horizonH 9 rfl rfl) q9 q10 _ q66 q67 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ q69 q71 q10 _ q74 q75 :);
                                             have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q15 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@expU_large _))) q10 _ q82 (@Tropic.checked q5 q16 _ 9 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q76) q83 :);
                                             have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 10 q8 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@expJ_large _))) q10 _ q90 (@Tropic.checked q5 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q91) :)
                                           exact Classical.byContradiction q93))
instance : Testable Copy := finTests (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast copyCount
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Step.one q5
                                          let q8 := expJ 1000000
                                          have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 horizonH q6) (@Iff.refl _) horizon_beyond
                                          let q12 := Tropic.Step.two q5
                                          let q13 := Tropic.Step.cost q5 q2
                                          let q14 := Q 450
                                          let q15 := expU 1000000
                                          let q16 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q14))
                                                                             (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => q6) fun h => horizonH))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Q 1000000000000)
                                            (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q15)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q15) fun h => q8) (Tropic.fork q5 11 (fun h =>
                                            Tropic.Step.cost q5 q8) fun h => Tropic.Op.sub q5 q2 q14))) }
                                          have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl)
                                          have q18 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q17)
                                          have q21 := fun (q19 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q19)
                                          have q27 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 9 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q2 _
                                            (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q14)))
                                          have q29 := Tropic.spot_intro q5 q16 12 (Tropic.Op.sub q5 q2 q14) 9 rfl rfl
                                          have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) copyCount_cast)
                                          have q33 := fun (q26 : ¬Tropic.Cmp q5 q12 q14 q2) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q28 (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 q30) :);
                                            (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))
                                               (Tropic.Pack.spot (Nat.pow 9 12)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q5 q16 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q14) (@And.left _ _ (@Q_large _))) :)
                                          let q35 := Tropic.Step.zero q5
                                          have q37 := fun (q34 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q35 q14) (@And.left _ _ (@Q_large _))
                                            (Tropic.Step.of_zero q5 q14 true q34)
                                          have q38 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q37
                                          have q39 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) (Tropic.Step.cost_lb q5 q2) q38 (Tropic.Mag.rootMark q5 q12)
                                          have q40 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Classical.byContradiction q33) q37 (Tropic.Mag.rootMark q5 q12)
                                          have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q14 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                          have q43 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                          have q46 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q15)
                                          have q48 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q15)
                                          have q49 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48)
                                          have q50 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q16 2 _ 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q49)
                                          have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) copyCount_cast)
                                          have q59 := fun (q56 : Tropic.Good q5 true true q2) => have q57 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast copyCount) q56 :);
                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q37 q57 :)
                                          have q61 := fun (q51 : ¬Tropic.Cmp q5 q12 q2 q14) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q51 :); have q54 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q53) :); have q55 := (Tropic.Lin.plus _ _ _ _ _
                                            (@Tropic.Lin.ofZero q5 q16 _ q2 _ (@Tropic.Lin.radd q5 q16 _ _ q29 q14 _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl)
                                            (@Tropic.Op.subRow q5 q2 q14))) _ q54 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))))) q55 0
                                                                                         (@Tropic.checked q5 q16 _ 9 rfl rfl) q59 :)
                                          have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) (Classical.byContradiction q61) q38 q46
                                          have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q16 _ q12 q14 _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 2 _ 9 rfl rfl)
                                            (@Tropic.Step.cost_lb q5 q14) q37 q46) _ q62
                                          have q67 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                                          have q69 := Tropic.spot_intro q5 q16 6 (Q 1000000000000) 9 rfl rfl
                                          have q70 := @Nat.le_of_ble_eq_true (Nat.succ 450) 1000000000000 rfl
                                          have q71 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q70)
                                          have q72 := Tropic.Mag.weak _ _ _ q12 _ _ q69 _ _ (@Tropic.spot_intro q5 q16 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q71) q46
                                          have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48))) _ q72
                                          have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q73
                                          have q75 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 9 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 9 6))))))) 9 rfl rfl
                                          have q79 := fun (q77 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q35 q15) (@And.left _ _ (@expU_large _))
                                            (Tropic.Step.of_zero q5 q15 true q77)
                                          have q80 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 8 q15 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q15) q79 q46
                                          have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q15 _ (@Tropic.spot_intro q5 q16 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q15 q48)) _ q80
                                          have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q81
                                          have q87 := fun (q85 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q35 q8) (@And.left _ _ (@expJ_large _))
                                            (Tropic.Step.of_zero q5 q8 true q85)
                                          have q88 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 10 q8 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 11 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q8) q87 q46
                                          have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q8 _ (@Tropic.spot_intro q5 q16 11 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 q14 q49)) _ q88
                                          have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q89
                                          have q93 := fun (q1 : ¬BelowHorizon q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q45 := (fun (q11 : Tropic.Cmp q5 q12 q13 q6) => have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                                            (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) q11 q21 (Tropic.Mag.rootMark q5 q12) :); have q23 := (Tropic.Mag.forceMark _ _ _ _ _
                                            (@Tropic.spot_intro q5 _ 0 q13 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q18 _ q22) (@Tropic.checked q5 q16 _ 9 rfl rfl) :); have q24 := (Tropic.Mag.marked _ _ _ _ _
                                            (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) q23 :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _
                                            (@Tropic.spot_intro q5 _ 4 q6 9 rfl rfl))) _ q24 :); have q41 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q42 q10 _ q41 q43 :); (Tropic.Mag.finish _ _ q44 :) :); have q47 := (Tropic.Mag.weak _ _ _ q12 _ _
                                            (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q21 q46 :); have q64 := (Tropic.Mag.plus _ _ _ _
                                            (Tropic.Mag.plus _ _ _ _ q47 _ q50) _ q63 :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 9 rfl rfl) _ q64 (@Tropic.checked q5 q16 _ 9 rfl rfl) :);
                                            have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 horizonH 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) (Classical.byContradiction q7)
                                            (Tropic.Step.cmp_z _ _ _ _ q9) q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q16 5 horizonH 9 rfl rfl) q9 q10 _ q66 q67 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ q69 q71 q10 _ q74 q75 :);
                                            have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q15 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                            (@expU_large _))) q10 _ q82 (@Tropic.checked q5 q16 _ 9 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q76) q83 :);
                                            have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 10 q8 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                            (@expJ_large _))) q10 _ q90 (@Tropic.checked q5 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q91) :)
                                          exact Classical.byContradiction q93))
instance : Testable Marker := finTests (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hnatCast markerCount
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Step.one q5
                                            let q8 := expJ 1000000
                                            have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 horizonH q6) (@Iff.refl _) horizon_beyond
                                            let q12 := Tropic.Step.two q5
                                            let q13 := Tropic.Step.cost q5 q2
                                            let q14 := Q 500
                                            let q15 := q14 ^ 1000
                                            let q16 := expU 1000000
                                            let q17 : (Tropic.Basis q5) := { base := 4007, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q2) fun h => q14)) (Tropic.fork q5 4
                                                                               (Tropic.fork q5 3 (fun h => q15) fun h => Tropic.Step.cost q5 q14) (Tropic.fork q5 5 (fun h => q6) fun h => horizonH))) (Tropic.fork q5 9 (Tropic.fork q5 7
                                              (fun h => Q 1000000000000) (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q16)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q16) fun h => q8)
                                              (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q8) fun h => Tropic.Op.sub q5 q2 q15))) }
                                            have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl)
                                            have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q18) 999
                                            have q21 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 13 _ 4007 rfl rfl) q15 _
                                              (Tropic.spot_intro q5 q17 3 q15 4007 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 1 q2 4007 rfl rfl) (@Tropic.Op.subRow q5 q2 q15)))
                                            have q23 := Tropic.spot_intro q5 q17 13 (Tropic.Op.sub q5 q2 q15) 4007 rfl rfl
                                            have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q15) markerCount_cast)
                                            let q27 := Tropic.Step.zero q5
                                            have q30 := fun (q26 : Tropic.Good q5 true true q15) => have q28 := (Tropic.Step.of_zero q5 q14 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q14 q15 999 rfl) (@Tropic.Step.sign_zero q5 q15
                                              (@Tropic.Step.pow_even q5 q14 q15 500 rfl) q26)) :); (@Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q27 q14) (@And.left _ _ (@Q_large _)) q28 :)
                                            have q32 := fun (q20 : ¬Tropic.Cmp q5 q12 q15 q2) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 1 q2 4007 rfl rfl) q20 :); have q25 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 1))) q22 (Tropic.Pack.spot (Nat.pow 4007 13)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q23 q24) :);
                                              (Tropic.Lin.finish q5 q17 true q15 true (Tropic.Pack.spot (Nat.pow 4007 3)) (Tropic.spot_intro q5 q17 3 q15 4007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 4007 13)) (Tropic.Pack.spot (Nat.pow 4007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 4007 1))) (Tropic.Pack.spot (Nat.pow 4007 13)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 0 (@Tropic.checked q5 q17 _ 4007 rfl rfl) q30 :)
                                            have q36 := fun (q33 : Tropic.Good q5 false false q15) => have q34 := (Tropic.Step.of_zero q5 q14 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q14 q15 999 rfl) q33) :);
                                              (@Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q27 q14) (@And.left _ _ (@Q_large _)) q34 :)
                                            have q37 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q36
                                            have q38 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q17 1 q2 4007 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 q13 4007 rfl rfl) (Tropic.Step.cost_lb q5 q2) q37
                                              (Tropic.Mag.rootMark q5 q12)
                                            have q41 := fun (q39 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q39)
                                            have q46 := fun (q44 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q27 q14) (@And.left _ _ (@Q_large _))
                                              (Tropic.Step.of_zero q5 q14 true q44)
                                            have q47 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q17 2 q14 4007 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q15 4007 rfl rfl) _ rfl q46
                                            have q48 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q47)
                                            have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q15 4007 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q2 4007 rfl rfl) (Classical.byContradiction q32) q36
                                              (Tropic.Mag.rootMark q5 q12)
                                            have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q14 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                            have q54 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4007 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 5)))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4007 5)) 999) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4007 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 4007 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4007 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4007 2)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 4007 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 5)))) 999) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4007 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 4007 3)))))))) 4007 rfl rfl
                                            have q57 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q16)
                                            have q60 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q16)
                                            have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                            have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q17 4 _ 4007 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q61)
                                            have q65 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q15) markerCount_cast)
                                            have q71 := fun (q68 : Tropic.Good q5 true true q2) => have q69 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast markerCount) q68 :);
                                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q36 q69 :)
                                            have q73 := fun (q63 : ¬Tropic.Cmp q5 q12 q2 q15) => have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 3 q15 4007 rfl rfl) q63 :); have q66 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 3))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q65) :);
                                              have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q2 _ (@Tropic.Lin.radd q5 q17 _ _ q23 q15 _ (Tropic.spot_intro q5 q17 3 q15 4007 rfl rfl) q2 _
                                              (Tropic.spot_intro q5 q17 1 q2 4007 rfl rfl) (@Tropic.Op.subRow q5 q2 q15))) _ q66 :);
                                              (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 4007 1)) (Tropic.spot_intro q5 q17 1 q2 4007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 4007 13)) (Tropic.Pack.spot (Nat.pow 4007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 3)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 13))))) q67 0 (@Tropic.checked q5 q17 _ 4007 rfl rfl) q71 :)
                                            have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q2 4007 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q15 4007 rfl rfl) (Classical.byContradiction q73) q37 q57
                                            have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q17 _ _ (@Tropic.Mag.weak q5 q17 _ q12 q14 _ (Tropic.spot_intro q5 q17 2 q14 4007 rfl rfl) _ _
                                              (@Tropic.spot_intro q5 q17 4 _ 4007 rfl rfl) (@Tropic.Step.cost_lb q5 q14) q46 q57) 1000) _ q74
                                            have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q62 1000) _ q75
                                            have q79 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4007 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 5)))) (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 4007 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 6))))) 4007 rfl rfl
                                            have q81 := Tropic.spot_intro q5 q17 7 (Q 1000000000000) 4007 rfl rfl
                                            have q82 := @Nat.le_of_ble_eq_true (Nat.succ 500) 1000000000000 rfl
                                            have q83 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q82)
                                            have q84 := Tropic.Mag.weak _ _ _ q12 _ _ q81 _ _ (@Tropic.spot_intro q5 q17 8 _ 4007 rfl rfl) (Tropic.Step.cost_lb q5 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q83) q57
                                            have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q17 _ _ _ (@Tropic.spot_intro q5 q17 8 _ 4007 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60))) _ q84
                                            have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ q18) _ q85
                                            have q87 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4007 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 5)))) (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 4007 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4007 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4007 8)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 4007 7))))))) 4007 rfl rfl
                                            have q91 := fun (q89 : Tropic.Good q5 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q27 q16) (@And.left _ _ (@expU_large _))
                                              (Tropic.Step.of_zero q5 q16 true q89)
                                            have q92 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q17 9 q16 4007 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 10 _ 4007 rfl rfl) (Tropic.Step.cost_lb q5 q16) q91 q57
                                            have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q17 _ q16 _ (@Tropic.spot_intro q5 q17 10 _ 4007 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q16 q60)) _ q92
                                            have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ q18) _ q93
                                            have q99 := fun (q97 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q27 q8) (@And.left _ _ (@expJ_large _))
                                              (Tropic.Step.of_zero q5 q8 true q97)
                                            have q100 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q17 11 q8 4007 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 12 _ 4007 rfl rfl) (Tropic.Step.cost_lb q5 q8) q99 q57
                                            have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q17 _ q8 _ (@Tropic.spot_intro q5 q17 12 _ 4007 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 q14 q61)) _ q100
                                            have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ q18) _ q101
                                            have q105 := fun (q1 : ¬BelowHorizon q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q49 := (Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl) _ _
                                              (Tropic.spot_intro q5 q17 2 q14 4007 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10 :); have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q49 999) _ q50 :);
                                              have q56 := (fun (q11 : Tropic.Cmp q5 q12 q13 q6) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q13 4007 rfl rfl) _ _
                                              (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl) q11 q41 (Tropic.Mag.rootMark q5 q12) :); have q43 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q38 _ q42) :);
                                              have q52 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q48 _ q51) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl) _ _
                                              (Tropic.spot_intro q5 q17 2 q14 4007 rfl rfl) q53 q10 _ q52 q54 :); (Tropic.Mag.finish _ _ q55 :) :); have q58 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q17 0 q13 4007 rfl rfl) _ _
                                              (Tropic.spot_intro q5 q17 1 q2 4007 rfl rfl) (Tropic.Step.cost_ub _ _ q56) q41 q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.ofUnit q5 q17 _ _ q47) :);
                                              have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 4007 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q59 _ q76) (@Tropic.checked q5 q17 _ 4007 rfl rfl) :);
                                              have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 6 horizonH 4007 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl) (Classical.byContradiction q7)
                                              (Tropic.Step.cmp_z _ _ _ _ q9) q77 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl) _ _
                                              (Tropic.spot_intro q5 q17 6 horizonH 4007 rfl rfl) q9 q10 _ q78 q79 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl) _ _ q81 q83 q10 _ q86 q87 :);
                                              have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 q16 4007 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@expU_large _))) q10 _ q94 (@Tropic.checked q5 q17 _ 4007 rfl rfl) :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q88) q95 :);
                                              have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 4007 rfl rfl) _ _ (Tropic.spot_intro q5 q17 11 q8 4007 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@expJ_large _))) q10 _ q102 (@Tropic.checked q5 q17 _ 4007 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q103) :)
                                            exact Classical.byContradiction q105))
instance : Testable Mask := finTests (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast maskCount
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Tropic.Step.one q5
                                          let q8 := expJ 1000000
                                          have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 horizonH q6) (@Iff.refl _) horizon_beyond
                                          let q12 := Tropic.Step.two q5
                                          let q13 := Tropic.Step.cost q5 q2
                                          let q14 := Q 500
                                          let q15 := q14 ^ 5
                                          let q16 := expU 1000000
                                          let q17 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q2) fun h => q14)) (Tropic.fork q5 4
                                                                             (Tropic.fork q5 3 (fun h => q15) fun h => Tropic.Step.cost q5 q14) (Tropic.fork q5 5 (fun h => q6) fun h => horizonH))) (Tropic.fork q5 9 (Tropic.fork q5 7
                                            (fun h => Q 1000000000000) (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q16)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q16) fun h => q8)
                                            (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q8) fun h => Tropic.Op.sub q5 q2 q15))) }
                                          have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl)
                                          have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q18) 4
                                          have q21 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 13 _ 27 rfl rfl) q15 _
                                            (Tropic.spot_intro q5 q17 3 q15 27 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 1 q2 27 rfl rfl) (@Tropic.Op.subRow q5 q2 q15)))
                                          have q23 := Tropic.spot_intro q5 q17 13 (Tropic.Op.sub q5 q2 q15) 27 rfl rfl
                                          have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q15) maskCount_cast)
                                          let q27 := Tropic.Step.zero q5
                                          have q29 := fun (q26 : Tropic.Good q5 true true q15) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q27 q14) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                            (@Tropic.Step.pow_odd q5 q14 q15 2 rfl _) q26)
                                          have q31 := fun (q20 : ¬Tropic.Cmp q5 q12 q15 q2) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 1 q2 27 rfl rfl) q20 :); have q25 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) q22 (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q23 q24) :);
                                            (Tropic.Lin.finish q5 q17 true q15 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q5 q17 3 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 1))) (Tropic.Pack.spot (Nat.pow 27 13)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 0 (@Tropic.checked q5 q17 _ 27 rfl rfl) q29 :)
                                          have q34 := fun (q32 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q27 q14) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                            (@Tropic.Step.pow_odd q5 q14 q15 2 rfl _) (@Tropic.Step.of_zero q5 q15 _ q32))
                                          have q35 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34
                                          have q36 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q17 1 q2 27 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 q13 27 rfl rfl) (Tropic.Step.cost_lb q5 q2) q35 (Tropic.Mag.rootMark q5 q12)
                                          have q39 := fun (q37 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                                          have q46 := fun (q42 : Tropic.Good q5 false false q14) => have q43 := (Tropic.Step.of_zero q5 q15 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q14 q15 4 rfl) q42) :); have q44 := (Iff.mp
                                            (Tropic.Step.pow_odd q5 q14 q15 2 rfl true) q43 :); (@Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q27 q14) (@And.left _ _ (@Q_large _)) q44 :)
                                          have q47 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q17 2 q14 27 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q15 27 rfl rfl) _ rfl q46
                                          have q48 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q47)
                                          have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q15 27 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q2 27 rfl rfl) (Classical.byContradiction q31) q34 (Tropic.Mag.rootMark q5 q12)
                                          have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q14 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                          have q54 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 27 2)) 5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))))) 27 rfl rfl
                                          have q57 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q16)
                                          have q60 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q16)
                                          have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                          have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q17 4 _ 27 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q61)
                                          have q65 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q15) maskCount_cast)
                                          have q71 := fun (q68 : Tropic.Good q5 true true q2) => have q69 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast maskCount) q68 :);
                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 q69 :)
                                          have q73 := fun (q63 : ¬Tropic.Cmp q5 q12 q2 q15) => have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 3 q15 27 rfl rfl) q63 :); have q66 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ _
                                            (@Tropic.Lin.ofZero q5 q17 _ q2 _ (@Tropic.Lin.radd q5 q17 _ _ q23 q15 _ (Tropic.spot_intro q5 q17 3 q15 27 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 1 q2 27 rfl rfl)
                                            (@Tropic.Op.subRow q5 q2 q15))) _ q66 :); (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q5 q17 1 q2 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))
                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) q67 0
                                                                                         (@Tropic.checked q5 q17 _ 27 rfl rfl) q71 :)
                                          have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q2 27 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q15 27 rfl rfl) (Classical.byContradiction q73) q35 q57
                                          have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q17 _ _ (@Tropic.Mag.weak q5 q17 _ q12 q14 _ (Tropic.spot_intro q5 q17 2 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 4 _ 27 rfl rfl)
                                            (@Tropic.Step.cost_lb q5 q14) q46 q57) 5) _ q74
                                          have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q62 5) _ q75
                                          have q79 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) 27 rfl rfl
                                          have q81 := Tropic.spot_intro q5 q17 7 (Q 1000000000000) 27 rfl rfl
                                          have q82 := @Nat.le_of_ble_eq_true (Nat.succ 500) 1000000000000 rfl
                                          have q83 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q82)
                                          have q84 := Tropic.Mag.weak _ _ _ q12 _ _ q81 _ _ (@Tropic.spot_intro q5 q17 8 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q83) q57
                                          have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q17 _ _ _ (@Tropic.spot_intro q5 q17 8 _ 27 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60))) _ q84
                                          have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ q18) _ q85
                                          have q87 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 27 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 27 7))))))) 27 rfl rfl
                                          have q91 := fun (q89 : Tropic.Good q5 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q27 q16) (@And.left _ _ (@expU_large _))
                                            (Tropic.Step.of_zero q5 q16 true q89)
                                          have q92 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q17 9 q16 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 10 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 q16) q91 q57
                                          have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q17 _ q16 _ (@Tropic.spot_intro q5 q17 10 _ 27 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q16 q60)) _ q92
                                          have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ q18) _ q93
                                          have q99 := fun (q97 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q27 q8) (@And.left _ _ (@expJ_large _))
                                            (Tropic.Step.of_zero q5 q8 true q97)
                                          have q100 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q17 11 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 q8) q99 q57
                                          have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q17 _ q8 _ (@Tropic.spot_intro q5 q17 12 _ 27 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 q14 q61)) _ q100
                                          have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ q18) _ q101
                                          have q105 := fun (q1 : ¬BelowHorizon q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q49 := (Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q17 2 q14 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10 :); have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q49 4) _ q50 :);
                                            have q56 := (fun (q11 : Tropic.Cmp q5 q12 q13 q6) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl) q11 q39
                                            (Tropic.Mag.rootMark q5 q12) :); have q41 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q36 _ q40) :); have q52 := (Tropic.Mag.plus _ _ _ _ q41 _
                                            (Tropic.Mag.plus _ _ _ _ q48 _ q51) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q17 2 q14 27 rfl rfl) q53 q10 _ q52 q54 :); (Tropic.Mag.finish _ _ q55 :) :); have q58 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q17 0 q13 27 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q17 1 q2 27 rfl rfl) (Tropic.Step.cost_ub _ _ q56) q39 q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.ofUnit q5 q17 _ _ q47) :);
                                            have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q59 _ q76) (@Tropic.checked q5 q17 _ 27 rfl rfl) :);
                                            have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 6 horizonH 27 rfl rfl) _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl) (Classical.byContradiction q7)
                                            (Tropic.Step.cmp_z _ _ _ _ q9) q77 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q17 6 horizonH 27 rfl rfl) q9 q10 _ q78 q79 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl) _ _ q81 q83 q10 _ q86 q87 :);
                                            have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 q16 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                            (@expU_large _))) q10 _ q94 (@Tropic.checked q5 q17 _ 27 rfl rfl) :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q88) q95 :);
                                            have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 5 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q17 11 q8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                            (@expJ_large _))) q10 _ q102 (@Tropic.checked q5 q17 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q103) :)
                                          exact Classical.byContradiction q105))
instance : Testable Batch := finTests (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hnatCast batchCount
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Tropic.Step.one q5
                                           let q8 := expJ 1000000
                                           have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 horizonH q6) (@Iff.refl _) horizon_beyond
                                           let q12 := Tropic.Step.two q5
                                           let q13 := Tropic.Step.cost q5 q2
                                           let q14 := Q 500
                                           let q15 := expU 1000000
                                           let q16 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q14))
                                                                              (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => q6) fun h => horizonH))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Q 1000000000000)
                                             (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q15)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q15) fun h => q8) (Tropic.fork q5 11 (fun h =>
                                             Tropic.Step.cost q5 q8) fun h => Tropic.Op.sub q5 q2 q14))) }
                                           have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl)
                                           have q18 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q17)
                                           have q21 := fun (q19 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q19)
                                           have q27 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 9 rfl rfl) q14 _
                                             (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q14)))
                                           have q29 := Tropic.spot_intro q5 q16 12 (Tropic.Op.sub q5 q2 q14) 9 rfl rfl
                                           have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) batchCount_cast)
                                           have q33 := fun (q26 : ¬Tropic.Cmp q5 q12 q14 q2) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q28 (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 q30) :);
                                             (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))
                                                (Tropic.Pack.spot (Nat.pow 9 12)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q5 q16 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q14) (@And.left _ _ (@Q_large _))) :)
                                           let q35 := Tropic.Step.zero q5
                                           have q37 := fun (q34 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q35 q14) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q5 q14 true q34)
                                           have q38 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q37
                                           have q39 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) (Tropic.Step.cost_lb q5 q2) q38 (Tropic.Mag.rootMark q5 q12)
                                           have q40 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Classical.byContradiction q33) q37 (Tropic.Mag.rootMark q5 q12)
                                           have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q14 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                           have q43 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                           have q46 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q15)
                                           have q48 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q15)
                                           have q49 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48)
                                           have q50 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q16 2 _ 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q49)
                                           have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) batchCount_cast)
                                           have q59 := fun (q56 : Tropic.Good q5 true true q2) => have q57 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast batchCount) q56 :);
                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q37 q57 :)
                                           have q61 := fun (q51 : ¬Tropic.Cmp q5 q12 q2 q14) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q51 :); have q54 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q53) :); have q55 := (Tropic.Lin.plus _ _ _ _ _
                                             (@Tropic.Lin.ofZero q5 q16 _ q2 _ (@Tropic.Lin.radd q5 q16 _ _ q29 q14 _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl)
                                             (@Tropic.Op.subRow q5 q2 q14))) _ q54 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))))) q55 0
                                                                                          (@Tropic.checked q5 q16 _ 9 rfl rfl) q59 :)
                                           have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) (Classical.byContradiction q61) q38 q46
                                           have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q16 _ q12 q14 _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 2 _ 9 rfl rfl)
                                             (@Tropic.Step.cost_lb q5 q14) q37 q46) _ q62
                                           have q67 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                                           have q69 := Tropic.spot_intro q5 q16 6 (Q 1000000000000) 9 rfl rfl
                                           have q70 := @Nat.le_of_ble_eq_true (Nat.succ 500) 1000000000000 rfl
                                           have q71 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q70)
                                           have q72 := Tropic.Mag.weak _ _ _ q12 _ _ q69 _ _ (@Tropic.spot_intro q5 q16 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q71) q46
                                           have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48))) _ q72
                                           have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q73
                                           have q75 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 9 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 6))))))) 9 rfl rfl
                                           have q79 := fun (q77 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q35 q15) (@And.left _ _ (@expU_large _))
                                             (Tropic.Step.of_zero q5 q15 true q77)
                                           have q80 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 8 q15 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q15) q79 q46
                                           have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q15 _ (@Tropic.spot_intro q5 q16 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q15 q48)) _ q80
                                           have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q81
                                           have q87 := fun (q85 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q35 q8) (@And.left _ _ (@expJ_large _))
                                             (Tropic.Step.of_zero q5 q8 true q85)
                                           have q88 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q16 10 q8 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 11 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 q8) q87 q46
                                           have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q8 _ (@Tropic.spot_intro q5 q16 11 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 q14 q49)) _ q88
                                           have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q17) _ q89
                                           have q93 := fun (q1 : ¬BelowHorizon q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q45 := (fun (q11 : Tropic.Cmp q5 q12 q13 q6) => have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) q11 q21 (Tropic.Mag.rootMark q5 q12) :); have q23 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (@Tropic.spot_intro q5 _ 0 q13 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q18 _ q22) (@Tropic.checked q5 q16 _ 9 rfl rfl) :); have q24 := (Tropic.Mag.marked _ _ _ _ _
                                             (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) q23 :); have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _
                                             (@Tropic.spot_intro q5 _ 4 q6 9 rfl rfl))) _ q24 :); have q41 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q14 9 rfl rfl) q42 q10 _ q41 q43 :); (Tropic.Mag.finish _ _ q44 :) :); have q47 := (Tropic.Mag.weak _ _ _ q12 _ _
                                             (Tropic.spot_intro q5 q16 0 q13 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 9 rfl rfl) (Tropic.Step.cost_ub _ _ q45) q21 q46 :); have q64 := (Tropic.Mag.plus _ _ _ _
                                             (Tropic.Mag.plus _ _ _ _ q47 _ q50) _ q63 :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 9 rfl rfl) _ q64 (@Tropic.checked q5 q16 _ 9 rfl rfl) :);
                                             have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 5 horizonH 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) (Classical.byContradiction q7)
                                             (Tropic.Step.cmp_z _ _ _ _ q9) q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _
                                             (Tropic.spot_intro q5 q16 5 horizonH 9 rfl rfl) q9 q10 _ q66 q67 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ q69 q71 q10 _ q74 q75 :);
                                             have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 8 q15 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@expU_large _))) q10 _ q82 (@Tropic.checked q5 q16 _ 9 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q76) q83 :);
                                             have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q16 10 q8 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@expJ_large _))) q10 _ q90 (@Tropic.checked q5 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q91) :)
                                           exact Classical.byContradiction q93))
instance : Testable BitSlot := finTests (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : (Hy ℝ) := hnatCast slotCount
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Tropic.Step.one q5
                                             let q8 := expJ 1000000
                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 horizonH q6) (@Iff.refl _) horizon_beyond
                                             let q12 := Tropic.Step.two q5
                                             let q13 := Tropic.Step.cost q5 q2
                                             let q14 := Q 0
                                             let q15 := U ^ 1024
                                             let q16 := expU 1000000
                                             have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q18 : (Tropic.Basis q5) := { base := 4103, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q2) (Tropic.fork q5 2 (fun h => q14) fun h =>
                                                                                q15)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6) (Tropic.fork q5 6 (fun h => horizonH) fun h => Q 1000000000000)))
                                                                                (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Q 1000000000000)) fun h => q16) (Tropic.fork q5 10 (fun h =>
                                               Tropic.Step.cost q5 q16) fun h => q8)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q8) fun h => 2) (Tropic.fork q5 14 (fun h => 2 * W) (Tropic.fork q5 15 (fun h =>
                                               2 * W + 2) fun h => Tropic.Op.sub q5 q2 (2 * W + 2))))) }
                                             have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl)
                                             have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q19) 1023
                                             have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q18 13 2 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
                                             have q23 := Tropic.Op.scaleMul q5 2 q15 (2 * W) 1 2 rfl (Tropic.Op.castRow q5 2)
                                             have q24 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q18 14 (2 * W) 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q15 4103 rfl rfl) _ _ q23
                                             have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (Tropic.spot_intro q5 q18 14 (2 * W) 4103 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q18 13 2 4103 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 15 _ 4103 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _
                                               (@Tropic.spot_intro q5 q18 16 _ 4103 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 15 _ 4103 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                             have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24) _ q25
                                             have q29 := fun (q27 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q27)
                                             have q30 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) (Classical.byContradiction q29)
                                             have q31 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 4103 5)) q30 2
                                             have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q26) _ q31
                                             have q34 := Tropic.spot_intro q5 q18 16 (Tropic.Op.sub q5 q2 (2 * W + 2)) 4103 rfl rfl
                                             have q35 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) slotCount_cast)
                                             let q38 := Tropic.Step.zero q5
                                             have q41 := fun (q37 : Tropic.Good q5 true true q15) => have q39 := (Tropic.Step.of_zero q5 q14 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q14 q15 1023 rfl) (@Tropic.Step.sign_zero q5 q15
                                               (@Tropic.Step.pow_even q5 q14 q15 512 rfl) q37)) :); (@Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q38 q14) (@And.left _ _ (@Q_large _)) q39 :)
                                             have q43 := fun (q21 : ¬Tropic.Cmp q5 q12 q15 q2) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) q21 :); have q36 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 1))) q33 (Tropic.Pack.spot (Nat.pow 4103 16)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q34 q35) :);
                                               (Tropic.Lin.finish q5 q18 true q15 true (Tropic.Pack.spot (Nat.pow 4103 3)) (Tropic.spot_intro q5 q18 3 q15 4103 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 5)) 2))) (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 14)) (Tropic.Pack.spot (Nat.pow 4103 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 15))))) (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 16)) (Tropic.Pack.spot (Nat.pow 4103 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 1))))))) (Tropic.Pack.times
                                                  (Tropic.Pack.spot (Nat.pow 4103 5)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 1))) (Tropic.Pack.spot (Nat.pow 4103 16))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 1 (@Tropic.checked q5 q18 _ 4103 rfl rfl) q41 :)
                                             have q47 := fun (q44 : Tropic.Good q5 false false q15) => have q45 := (Tropic.Step.of_zero q5 q14 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q14 q15 1023 rfl) q44) :);
                                               (@Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q38 q14) (@And.left _ _ (@Q_large _)) q45 :)
                                             have q48 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q47
                                             have q49 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q13 4103 rfl rfl) (Tropic.Step.cost_lb q5 q2) q48
                                               (Tropic.Mag.rootMark q5 q12)
                                             have q52 := fun (q50 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q50)
                                             have q57 := fun (q55 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q38 q14) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.of_zero q5 q14 true q55)
                                             have q58 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q18 2 q14 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q15 4103 rfl rfl) _ rfl q57
                                             have q59 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q58)
                                             have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 3 q15 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) (Classical.byContradiction q43) q47
                                               (Tropic.Mag.rootMark q5 q12)
                                             have q64 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q14 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                             have q65 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 5)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 5)) 1023) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 4103 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 2)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 4103 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 5)))) 1023) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 4103 3)))))))) 4103 rfl rfl
                                             have q68 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q16)
                                             have q71 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q14) (Q 1000000000000)) q16)
                                             have q72 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q71)
                                             have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 4 _ 4103 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q72)
                                             have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.rzNeg q5 q18 _ q22) _ (@Tropic.Lin.rzNeg q5 q18 _ q24)) _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _
                                               (Tropic.spot_intro q5 q18 14 (2 * W) 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 13 2 4103 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 15 _ 4103 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q18 _ _ q34 _ _
                                               (@Tropic.spot_intro q5 q18 15 _ 4103 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                             have q77 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q19)
                                             have q88 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) slotCount_cast)
                                             have q93 := fun (q90 : Tropic.Good q5 true true q2) => have q91 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast slotCount) q90 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q47 q91 :)
                                             have q101 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 5)))) (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 4103 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 6))))) 4103 rfl rfl
                                             have q103 := Tropic.spot_intro q5 q18 7 (Q 1000000000000) 4103 rfl rfl
                                             have q104 := @Nat.le_of_ble_eq_true (Nat.succ 0) 1000000000000 rfl
                                             have q105 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 1000000000000) q6) (@Iff.refl _) (Q_gap q104)
                                             have q106 := Tropic.Mag.weak _ _ _ q12 _ _ q103 _ _ (@Tropic.spot_intro q5 q18 8 _ 4103 rfl rfl) (Tropic.Step.cost_lb q5 (Q 1000000000000)) (Tropic.Step.cmp_z _ _ _ _ q105) q68
                                             have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q18 _ _ _ (@Tropic.spot_intro q5 q18 8 _ 4103 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q71))) _ q106
                                             have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ q19) _ q107
                                             have q109 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 5)))) (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 4103 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 8)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 4103 7))))))) 4103 rfl rfl
                                             have q113 := fun (q111 : Tropic.Good q5 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q38 q16) (@And.left _ _ (@expU_large _))
                                               (Tropic.Step.of_zero q5 q16 true q111)
                                             have q114 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q18 9 q16 4103 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 10 _ 4103 rfl rfl) (Tropic.Step.cost_lb q5 q16) q113 q68
                                             have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q18 _ q16 _ (@Tropic.spot_intro q5 q18 10 _ 4103 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q16 q71)) _ q114
                                             have q116 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ q19) _ q115
                                             have q121 := fun (q119 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 q38 q8) (@And.left _ _ (@expJ_large _))
                                               (Tropic.Step.of_zero q5 q8 true q119)
                                             have q122 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q18 11 q8 4103 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 12 _ 4103 rfl rfl) (Tropic.Step.cost_lb q5 q8) q121 q68
                                             have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q18 _ q8 _ (@Tropic.spot_intro q5 q18 12 _ 4103 rfl rfl) (@Tropic.Mag.leftMark q5 _ q8 q14 q72)) _ q122
                                             have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ q19) _ q123
                                             have q127 := fun (q1 : ¬BelowHorizon q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q2 horizonH q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q10 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q60 := (Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q18 2 q14 4103 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10 :); have q62 := (Tropic.Mag.plus _ _ _ _
                                               (Tropic.Mag.times _ _ _ _ q60 1023) _ q61 :); have q67 := (fun (q11 : Tropic.Cmp q5 q12 q13 q6) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q13 4103 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) q11 q52 (Tropic.Mag.rootMark q5 q12) :); have q54 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q49 _ q53) :);
                                               have q63 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q59 _ q62) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q18 2 q14 4103 rfl rfl) q64 q10 _ q63 q65 :); (Tropic.Mag.finish _ _ q66 :) :); have q69 := (Tropic.Mag.weak _ _ _ q12 _ _
                                               (Tropic.spot_intro q5 q18 0 q13 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) (Tropic.Step.cost_ub _ _ q67) q52 q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _
                                               (@Tropic.Mag.ofUnit q5 q18 _ _ q58) :); have q82 := (fun (q76 : Tropic.Cmp q5 q12 q2 q6) => have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.plus q5 q18 q8 _
                                               (@Tropic.Mag.weak q5 q18 q8 q12 q13 _ (Tropic.spot_intro q5 q18 0 q13 4103 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) (Tropic.Step.cost_ub _ _ q67) q52
                                               (@Tropic.Mag.twoMark q5 q8)) _ (@Tropic.Mag.weak q5 q18 q8 q12 q2 _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) q76 q48
                                               (@Tropic.Mag.twoMark q5 q8))) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q13 4103 rfl rfl) _ q78 (@Tropic.checked q5 q18 _ 4103 rfl rfl) :);
                                               have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 6 horizonH 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) (Classical.byContradiction q7)
                                               (Tropic.Step.cmp_z _ _ _ _ q9) q79 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q18 6 horizonH 4103 rfl rfl) q9 q10 _ q80 (@Tropic.checked q5 q18 _ 4103 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :) :); have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) q82 :); have q84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 5))) q83 2 :);
                                               have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q75) _ q84 :); have q95 := (fun (q74 : ¬Tropic.Cmp q5 q12 q2 q15) => have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q5 q18 3 q15 4103 rfl rfl) q74 :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 3))) q86 2 :);
                                               have q89 := (Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 16))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q34 q88) :); (Tropic.Lin.finish q5 q18 true q2 true
                                               (Tropic.Pack.spot (Nat.pow 4103 1)) (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 5)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 4103 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4103 3)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 4103 14)) (Tropic.Pack.spot (Nat.pow 4103 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4103 16))
                                               (Tropic.Pack.spot (Nat.pow 4103 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 5))) 2)) (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 3))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4103 16))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q89) 0
                                               (@Tropic.checked q5 q18 _ 4103 rfl rfl) q93 :) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q15 4103 rfl rfl)
                                               (Classical.byContradiction q95) q48 q68 :); have q97 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q18 _ _ (@Tropic.Mag.weak q5 q18 _ q12 q14 _
                                               (Tropic.spot_intro q5 q18 2 q14 4103 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 4 _ 4103 rfl rfl) (@Tropic.Step.cost_lb q5 q14) q57 q68) 1024) _ q96 :); have q98 := (Tropic.Mag.plus _ _ _ _
                                               (Tropic.Mag.times _ _ _ _ q73 1024) _ q97 :); have q99 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 4103 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q70 _ q98)
                                               (@Tropic.checked q5 q18 _ 4103 rfl rfl) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 6 horizonH 4103 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl)
                                               (Classical.byContradiction q7) (Tropic.Step.cmp_z _ _ _ _ q9) q99 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q18 6 horizonH 4103 rfl rfl) q9 q10 _ q100 q101 :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) _ _ q103 q105 q10 _ q108 q109 :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q18 9 q16 4103 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@expU_large _))) q10 _ q116 (@Tropic.checked q5 q18 _ 4103 rfl rfl) :);
                                               have q118 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q110) q117 :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q6 4103 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q18 11 q8 4103 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@expJ_large _))) q10 _ q124 (@Tropic.checked q5 q18 _ 4103 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q118 q125) :)
                                             exact Classical.byContradiction q127))

instance : Testable Col := by
  rw [testable_iff_card]
  have : 0 ≤ (hcard Col : ℝˢ) := by (suffices q0 : ∀ (capture : Rack), @LE.le ℝ _ 0 (Nat.cast (Nat.card (Rack.Col capture))) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Col)
                                        have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                          have q15 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                          have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Rack.Col (q2 i))
                                          (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Col) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Col) _
                                          (fun i => Nat.card (Rack.Col (q2 i))) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Col)) _ (fun i => Nat.cast (Nat.card
                                          (Rack.Col (q2 i)))) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q10) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ q12 (fun
                                          (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q15 :)
                                        exact Transfer.doneClose _ _ q17); intro capture); positivity
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard Col)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q9 := Q 501
   let q10 := Q 1000000000000
   let q11 := expU 1000000
   let q12 := expJ 1000000
   let q13 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) q10) q11) q12
   have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
   have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
   let q16 := Tropic.Step.cost q5 q9
   let q17 := Tropic.Step.cost q5 horizonH
   let q18 := Tropic.Op.sub q5 q9 q2
   let q19 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q16)) (Tropic.fork q5 3 (fun h => q9) (Tropic.fork q5 4 (fun h => q10)
                                      fun h => Tropic.Step.cost q5 q10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q11) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q11) fun h => q12)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h =>
     Tropic.Step.cost q5 q12) fun h => horizonH) (Tropic.fork q5 11 (fun h => q17) fun h => q18))) }
   have q20 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q19 2 q16 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q15)
   have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q20
   let q23 := Tropic.Step.zero q5
   have q25 := fun (q22 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q23 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q9 true q22)
   let q26 := Tropic.Step.two q5
   have q27 := Tropic.Mag.weak q5 q19 q13 q26 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q19 3 q9 9 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q19 2 q16 9 rfl rfl) (Tropic.Step.cost_lb q5 q9) q25
     (Tropic.Mag.twoMark q5 q13)
   have q29 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 12 q18 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 1 q2 9 rfl rfl) q9 _
     (Tropic.spot_intro q5 q19 3 q9 9 rfl rfl) (@Tropic.Op.subRow q5 q9 q2)))
   have q33 := fun (q31 : ¬Tropic.Good q5 true false q18) => Iff.mp (Tropic.Op.ltNot q5 q2 q9) col_card_bound (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q9 q2) (@Tropic.Step.sign_cover q5 q18 q31))
   have q34 := Tropic.Lin.ofGood q5 q19 true q2 false q18 (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.spot_intro q5 q19 12 q18 9 rfl rfl) (Classical.byContradiction q33)
   have q43 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 0 q6 9 rfl rfl)
   have q46 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q10 (Tropic.Mag.leftMark _ _ _ _ q14))
   have q47 := @Nat.le_of_ble_eq_true (Nat.succ 501) 1000000000000 rfl
   have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (Q_gap q47)
   have q49 := Tropic.spot_intro q5 q19 5 (Tropic.Step.cost q5 q10) 9 rfl rfl
   have q50 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q19 4 q10 9 rfl rfl) _ _ q49 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q5 q13)
   have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q45) _ (Tropic.Mag.plus _ _ _ _ q46 _ q50)
   have q52 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q19 4 q10 9 rfl rfl) q48 q8 _ q51 q52
   have q54 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q11 q14)
   have q57 := fun (q55 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q23 q11) (@And.left _ _ (@expU_large _)) (Tropic.Step.of_zero q5 q11 true q55)
   have q58 := Tropic.spot_intro q5 q19 7 (Tropic.Step.cost q5 q11) 9 rfl rfl
   have q59 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q19 6 q11 9 rfl rfl) _ _ q58 (Tropic.Step.cost_lb q5 q11) q57 (Tropic.Mag.twoMark q5 q13)
   have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q45) _ (Tropic.Mag.plus _ _ _ _ q54 _ q59)
   have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q19 6 q11 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@expU_large _))) q8 _ q60
     (@Tropic.checked q5 q19 _ 9 rfl rfl)
   have q63 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q12 (Tropic.Mag.rootMark q5 q13))
   have q66 := fun (q64 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q23 q12) (@And.left _ _ (@expJ_large _)) (Tropic.Step.of_zero q5 q12 true q64)
   have q67 := Tropic.spot_intro q5 q19 9 (Tropic.Step.cost q5 q12) 9 rfl rfl
   have q68 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q19 8 q12 9 rfl rfl) _ _ q67 (Tropic.Step.cost_lb q5 q12) q66 (Tropic.Mag.twoMark q5 q13)
   have q69 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q45) _ (Tropic.Mag.plus _ _ _ _ q63 _ q68)
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q19 8 q12 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@expJ_large _))) q8 _ q69
     (@Tropic.checked q5 q19 _ 9 rfl rfl)
   have q71 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q19 11 q17 9 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q15)
   have q72 := @Iff.mp _ (¬Tropic.Cmp q5 q12 horizonH q6) (@Iff.refl _) horizon_beyond
   have q73 := Tropic.Mag.weak q5 q19 q13 q26 horizonH (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.spot_intro q5 q19 10 horizonH 9 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 9 11)) (Tropic.spot_intro q5 q19 11 q17 9 rfl rfl)
     (Tropic.Step.cost_lb q5 horizonH) (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q5 q13)
   have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q45) _ (Tropic.Mag.plus _ _ _ _ q71 _ q73)
   have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q19 10 horizonH 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) horizon_beyond) q8 _ q74 (@Tropic.checked q5 q19 _ 9 rfl rfl)
   have q77 := fun (q1 : ¬Grow horizonH q2 1) => have q38 := (fun (q36 : Tropic.Good q5 true true q2) => have q37 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard Col)) q36 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q37 :) :);
     have q40 := (fun (q28 : ¬Tropic.Cmp q5 q26 q2 q9) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 3 q9 9 rfl rfl) q28 :); have q35 := (Tropic.Lin.plus q5 q19 true q2 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 3))) q30 (Tropic.Pack.spot (Nat.pow 9 12)) q34 :); (Tropic.Lin.finish q5 q19 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q19 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 12)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.spot
     (Nat.pow 9 12)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q35) 0 (@Tropic.checked q5 q19 _ 9 rfl rfl) q38 :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q9 9 rfl rfl)
     (Classical.byContradiction q40) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 q13) :); have q42 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q27 _ q41) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q19 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q2 9 rfl rfl) q1 q8 _ q42 q43 :); have q62 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q53) q61 :); have q76 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q62 q70) q75 :); (Tropic.Mag.finish _ _ q76 :)
   exact Classical.byContradiction q77)

instance : Testable (fixed Bool) := by
  rw [testable_iff_card]
  have c : (hcard (fixed Bool) : ℝˢ) = 2 := by (suffices q0 : Eq (α := ℝ) (Nat.cast (Nat.card Bool)) (Nat.cast (nat_lit 2)) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q1 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (fixed Bool))
                                                   have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                   have q3 := @Transfer.tr_std ShelfModel.Stage.first Type Bool
                                                   have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q2 q3
                                                   have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed Bool)) _ q4
                                                   have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (fixed Bool)) _ (fun i => Nat.card Bool) q2 q5
                                                   have q7 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
                                                   have q8 := Transfer.tr_eq _ _ (hnatCast (hcard (fixed Bool))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q6) q7
                                                   exact Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0))); simp
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard (fixed Bool))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) 2 2 11 rfl rfl
   have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) 0 q6 11 rfl rfl
   have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q5 2)
   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 2)
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
   have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) 3 (Tropic.Op.sub q5 q2 2) 11 rfl rfl
   have q17 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) c)
   have q26 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) 1 q2 11 rfl rfl
   have q28 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
   have q30 := fun (q1 : ¬Grow horizonH q2 1) => have q23 := (fun (q21 : Tropic.Good q5 true true q2) => have q22 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (fixed Bool))) q21 :);
     (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q22 :) :); have q25 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q18 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) 2 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q16 q17) :); have q20 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q2 _ q15) _ q19 :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) true q2 true
     (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q20 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q23 :) :);
     have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q12 (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 horizonH) :);
     have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q26 q1 q8 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
   exact Classical.byContradiction q30)

example : Testable Row := inferInstance
example : Testable Bit := inferInstance

end OAI.NumberTheory.RankCircuits.Igneous
