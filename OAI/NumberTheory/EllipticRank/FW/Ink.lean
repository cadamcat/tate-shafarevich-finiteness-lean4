-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FW.Face
public import OAI.NumberTheory.EllipticRank.FW.Vertex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

def terminal (p : (fixed Stage)) : Scene p := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (fun ρ => Board.terminal (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                     (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Board ρ.2) (fun ρ => Board.terminal ρ.2) _ (Transfer.Prog.readType
                                                     ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :);
                                                     (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                   exact Transfer.doneClose _ _ q8))

def miss (p : (fixed Stage)) (i : Color) (x : (fixed Glyph)) : Scene p :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Stage) × Hue) × Glyph) (fun ρ => Board (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Board.one (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Stage) × Hue) (fun ρ => Glyph) (fixed Glyph) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Hue) Color (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) i) x)
    (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → Hue) (q5 : Rep q1 i q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q4 q8 q5 :); have q12 := (fun
         (q6 : ShelfModel.Sample → Glyph) (q7 : Rep q1 x q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Glyph) (fixed Glyph) _ x _ q6 q9 q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.2) (fun ρ =>
         Board.one ρ.1.1.2 ρ.1.2 ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q10
         (@Transfer.Prog.rep_readType q1 _ _ _ _ q8) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Glyph) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type Hue) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q16 :)
       exact Transfer.doneClose _ _ q18))

namespace Cube
variable {p : (NSA.fixed Stage)} (a : Cube p V)

/-- Terminal fog kernel. -/
def sheet : V.Sub := a.drop (terminal p) F

/-- For non-fog color `i`, the arm at terminal obtained by resetting `i`
(with glyph `x`) and completing. Lives in `sheet`, of dimension ~48
in signal units. -/
def ink (i : Color) (x : Glyph) : V.Sub := a.arm (miss p i (std x)) i

theorem ink_in (i x) (nf : i ≠ F) : a.ink i x ≤ a.sheet := by
  have h := a.ride_drop (miss p i (std x)) i F nf
  rw [show (miss p i (std x)).fill i = terminal p by
    (suffices q0 : ∀ (i : Hue), ¬i = fog → ∀ {p : Stage}, Board.push (Board.one p i x) i (Stage.full p i) = Board.terminal p from (by
        set_option backward.isDefEq.respectTransparency false in
        have q9 := @Scene.push._proof_1 p (miss p i (std x)) i (width p i)
        let q21 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
        have q29 := fun (q11 : ShelfModel.Stage) => have q27 := (fun (q12 : ShelfModel.Sample → Stage) (q13 : Rep q11 p q12) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q12
          (@Transfer.Prog.models_empty q11) q13 :); have q25 := (fun (q14 : ShelfModel.Sample → Hue) (q15 : Rep q11 i q14) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q14 q18 q15 :); have q23 := (fun
          (q16 : ShelfModel.Sample → Glyph) (q17 : Rep q11 (std x) q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Glyph) (NSA.fixed Glyph) _ (std x) _ q16 q19 q17 :); have q22 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.2)
          (fun ρ => Board.one ρ.1.1.2 ρ.1.2 ρ.2) _ q21 _ q20 (@Transfer.Prog.rep_readType q11 _ _ _ _ q18) :); (Transfer.doneBase q11 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Glyph) q23 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Hue) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Stage) q27 :)
        have q42 := fun (q35 : ShelfModel.Stage) => have q40 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q36
          (@Transfer.Prog.models_empty q35) q37 :); have q39 := (Transfer.Prog.fits _ (fun ρ => Board ρ.2) (fun ρ => Board.terminal ρ.2) _ q21 _ q38 (@Transfer.Prog.rep_readType q35 _ _ _ _ q38) :); (Transfer.doneBase q35 _ q39 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q40 :)
        have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Hue) (q3 : Rep q1 i q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 Hue fog) :); have q50 := (fun (q5 : Reidx q1)
          (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = fog) => have q48 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q5.stage p q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q7
          (@Transfer.Prog.models_empty q5.stage) q8 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q10
          (@Rep.reidx q1 _ _ i q2 q3 q5)) (@Transfer.tr_std _ _ x)) :); have q31 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
          (NSA.fixed Stage) Transfer.Prog.empty p) (miss p i (std x)) (fun i => ⟨PUnit.unit, q7 i⟩) (fun i => Board.one (q7 i) (q2 (q5.run i)) x) q10 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q2
          (q5.run i)) q31 (Rep.reidx q3 q5) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q10 (Rep.reidx q3 q5)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (NSA.fixed ℕ) _ (width p i) _ (fun i => Stage.full (q7 i) (q2 (q5.run i))) q32 q33 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q10 :); have q44 := (Transfer.tr_eq _ _ (Scene.fill (miss p i
          (std x)) i) (terminal p) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q34) q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => @q0 _ (q6 q45) (q7 q45) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q44 q46) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type Stage) q48 :) :); (Transfer.dischargeProof _ _ _ nf _ (Transfer.tr_not _ _ q4) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q52 :)
        exact Transfer.doneClose _ _ q54); clear p a ink_in i nf h; intro i nf p); exact Board.one_push p i nf x] at h
  exact h

theorem sheet_bound : a.sheet.dim ≤ a.signal * 48 + 3 * a.δ := by
  have h := (a.fog_bill (terminal p) (by (suffices q0 : ∀ {p : Stage}, (Board.terminal p).n fog = 0 from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
                                             have q13 := fun (q5 : ShelfModel.Stage) => have q11 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                               (NSA.fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Board ρ.2) (fun ρ => Board.terminal ρ.2) _ q9 _ q8
                                               (@Transfer.Prog.rep_readType q5 _ _ _ _ q8) :); (Transfer.doneBase q5 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q11 :)
                                             have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                               (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q4 :); have q15 := (@Transfer.Prog.models_push q1
                                               ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (terminal p) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i =>
                                               Board.terminal (q2 i)) q4 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n fog = 0) _ _ q15 :); have q18 := (Transfer.finish (Scene.Fresh (terminal p)) _ q16 (fun
                                               (q17 : ShelfModel.Sample) => @q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q19 :)
                                             exact Transfer.doneClose _ _ q21); clear p a sheet_bound; intro p); rfl)).2
  rw [show (terminal p).count = 48 by (suffices q0 : ∀ {p : Stage}, Shape.count (Board.terminal p).toShape = Nat.cast (nat_lit 48) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
                                          have q13 := fun (q5 : ShelfModel.Stage) => have q11 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q6
                                            (@Transfer.Prog.models_empty q5) q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Board ρ.2) (fun ρ => Board.terminal ρ.2) _ q9 _ q8 (@Transfer.Prog.rep_readType q5 _ _ _ _ q8) :);
                                            (Transfer.doneBase q5 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q11 :)
                                          have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q4 :); have q15 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage)
                                            (fun ρ => Board ρ.2) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (terminal p) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Board.terminal
                                            (q2 i)) q4 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.count._proof_1 p (terminal p)) _ q15 :); have q17 := (Transfer.tr_eq _ _ (Scene.count (terminal p)) _ _ _ q16
                                            (@Transfer.tr_std q1 ℝ (Nat.cast 48)) :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => @q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q20 :)
                                          exact Transfer.doneClose _ _ q22); clear p a sheet_bound h; intro p); exact Board.count_terminal p] at h
  simpa [sheet] using h

theorem mark_bound (x) : (a.ink M x).dim ≤ a.signal + 3 * a.δ := by
  have h := (a.arm_bill (s := miss p M (std x)) (by (suffices q0 : ∀ {p : Stage}, (Board.one p mark x).n fog = 0 from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        let q15 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
                                                        have q23 := fun (q5 : ShelfModel.Stage) => have q21 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                          (NSA.fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q19 := (fun (q8 : ShelfModel.Sample → Hue) (q9 : Rep q5 M q8) => have q13 := (Transfer.Prog.models_push _
                                                          (fun ρ => Hue) Color _ M _ q8 q12 q9 :); have q17 := (fun (q10 : ShelfModel.Sample → Glyph) (q11 : Rep q5 (std x) q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Glyph)
                                                          (NSA.fixed Glyph) _ (std x) _ q10 q13 q11 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.2) (fun ρ => Board.one ρ.1.1.2 ρ.1.2 ρ.2) _ q15 _ q14
                                                          (@Transfer.Prog.rep_readType q5 _ _ _ _ q12) :); (Transfer.doneBase q5 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Glyph) q17 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Hue) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q21 :)
                                                        have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                          (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _
                                                          (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ M _ _ q4 (@Transfer.tr_std q1 _ _)) (@Transfer.tr_std q1 _ x)) :);
                                                          have q25 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
                                                          (miss p M (std x)) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Board.one (q2 i) mark x) q4 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n fog = 0) _ _ q25 :);
                                                          have q28 := (Transfer.finish (Scene.Fresh (miss p M (std x))) _ q26 (fun (q27 : ShelfModel.Sample) => @q0 (q2 q27)) :); (Transfer.doneBase q1 _ q28 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q29 :)
                                                        exact Transfer.doneClose _ _ q31); clear p a mark_bound; intro p); rfl) mark_nf).2
  rw [show (miss p M (std x)).count = 1 by (suffices q0 : ∀ {p : Stage}, Shape.count (Board.one p mark x).toShape = 1 from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q15 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
                                               have q23 := fun (q5 : ShelfModel.Stage) => have q21 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                 (NSA.fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q19 := (fun (q8 : ShelfModel.Sample → Hue) (q9 : Rep q5 M q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Hue) Color _ M _ q8 q12 q9 :); have q17 := (fun (q10 : ShelfModel.Sample → Glyph) (q11 : Rep q5 (std x) q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Glyph) (NSA.fixed Glyph) _
                                                 (std x) _ q10 q13 q11 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.2) (fun ρ => Board.one ρ.1.1.2 ρ.1.2 ρ.2) _ q15 _ q14 (@Transfer.Prog.rep_readType q5 _ _ _ _ q12) :);
                                                 (Transfer.doneBase q5 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Glyph) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Hue) q19 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q21 :)
                                               have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                 (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
                                                 (@Transfer.Prog.models_push q1 _ _ _ _ M _ _ q4 (@Transfer.tr_std q1 _ _)) (@Transfer.tr_std q1 _ x)) :); have q25 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                                 Board ρ.2) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (miss p M (std x)) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Board.one
                                                 (q2 i) mark x) q4 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.count._proof_1 p (miss p M (std x))) _ q25 :); have q27 := (Transfer.tr_eq _ _ (Scene.count (miss p M
                                                 (std x))) _ _ _ q26 (@Transfer.tr_std q1 ℝ 1) :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => @q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
                                               exact Transfer.doneClose _ _ q32); clear p a mark_bound h; intro p); exact Board.count_mark _ _ rfl] at h
  simpa [ink] using h

theorem mark_incident {i : Hue} {x y : Glyph}
    (nf : i ≠ fog) (h : Compat i y mark x) :
    a.signal - 8 * a.δ ≤ (a.ink M x ⊓ a.ink (std i) y).dim := by
  obtain ⟨s,fresh,count,e,f⟩ :
      ∃ s : Scene p, s.Fresh ∧ s.count = 1 ∧
        s.fill (std i) = miss p M (std x) ∧
        s.fill M = miss p (std i) (std y) := by
    (suffices q0 : ∀ {p : Stage}, ∃ s, s.n fog = 0 ∧ Shape.count s.toShape = 1 ∧ Board.push s i (Stage.full p i) = Board.one p mark x ∧ Board.push s mark (Stage.full p mark) = Board.one p i y from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
        have q35 := fun (q18 : ShelfModel.Stage) => have q33 := (fun (q19 : ShelfModel.Sample → Stage) (q20 : Rep q18 p q19) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q19
          (@Transfer.Prog.models_empty q18) q20 :); have q31 := (fun (q21 : ShelfModel.Sample → Hue) (q22 : Rep q18 M q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ M _ q21 q25 q22 :); have q29 := (fun
          (q23 : ShelfModel.Sample → Glyph) (q24 : Rep q18 (std x) q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Glyph) (NSA.fixed Glyph) _ (std x) _ q23 q26 q24 :); have q28 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.2)
          (fun ρ => Board.one ρ.1.1.2 ρ.1.2 ρ.2) _ q8 _ q27 (@Transfer.Prog.rep_readType q18 _ _ _ _ q25) :); (Transfer.doneBase q18 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Glyph) q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Hue) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stage) q33 :)
        have q59 := fun (q42 : ShelfModel.Stage) => have q57 := (fun (q43 : ShelfModel.Sample → Stage) (q44 : Rep q42 p q43) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q43
          (@Transfer.Prog.models_empty q42) q44 :); have q55 := (fun (q45 : ShelfModel.Sample → Hue) (q46 : Rep q42 (std i) q45) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ (std i) _ q45 q49 q46 :); have q53 := (fun
          (q47 : ShelfModel.Sample → Glyph) (q48 : Rep q42 (std y) q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Glyph) (NSA.fixed Glyph) _ (std y) _ q47 q50 q48 :); have q52 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.2)
          (fun ρ => Board.one ρ.1.1.2 ρ.1.2 ρ.2) _ q8 _ q51 (@Transfer.Prog.rep_readType q42 _ _ _ _ q49) :); (Transfer.doneBase q42 _ q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Glyph) q53 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Hue) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Stage) q57 :)
        have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q63 := (fun (q4 : Scene p) (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Board (q2 (q5.run i)))
          (q7 : Rep q5.stage q4 q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ q4 _ q6 q9 q7 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n fog = 0) _ _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Scene.count._proof_1 p q4) _ q10 :); have q13 := (Transfer.tr_eq _ _ (Scene.count q4) _ _ _ q12 (@Transfer.tr_std q5.stage ℝ 1) :); have q14 := (@Scene.push._proof_1 p q4 (std i) (width p (std i)) :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p (std i)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q9 (@Transfer.tr_std _ _ i)) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ (std i) _
          (fun i_1 => i) q10 (@Transfer.tr_std q5.stage Hue i) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (width p (std i)) _ (fun i_1 => Stage.full (q2 (q5.run i_1)) i) q16 q15 :);
          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q9 (@Transfer.tr_std _ _ _)) (@Transfer.tr_std _ _ x)) :);
          have q37 := (Transfer.tr_eq _ _ (Scene.fill q4 (std i)) (miss p M (std x)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q17) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p M) _
          (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q9 (@Transfer.tr_std _ _ _)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ M _ (fun i => mark) q10 (@Transfer.tr_std q5.stage Hue mark) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (width p M) _ (fun i => Stage.full (q2 (q5.run i)) mark) q39 q38 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p q4 M
          (width p M)) _ q40 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q9 (@Transfer.tr_std q5.stage Hue i))
          (@Transfer.tr_std _ _ y)) :); have q61 := (Transfer.tr_eq _ _ (Scene.fill q4 M) (miss p (std i) (std y)) _ _ q41 q60 :); have q62 := (Transfer.tr_and _ _ _ _ q13 (Transfer.tr_and _ _ _ _ q37 q61) :); (Transfer.tr_and
          (Scene.Fresh q4) _ _ _ q11 q62 :) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Board ρ.2) _ _ q64 :); have q66 := (@Transfer.tr_ex q1 q8 (fun i => Board (q2 i)) (fun s => Scene.Fresh s ∧ Scene.count s = 1 ∧ Scene.fill s (std i) = miss p M (std x) ∧ Scene.fill s M = miss p (std i) (std y)) (fun i_1 s =>
          s.n fog = 0 ∧ Shape.count s.toShape = 1 ∧ Board.push s i (Stage.full (q2 i_1) i) = Board.one (q2 i_1) mark x ∧ Board.push s mark (Stage.full (q2 i_1) mark) = Board.one (q2 i_1) i y) q65 q63 :); have q68 := (Transfer.finish _ _ q66
          (fun (q67 : ShelfModel.Sample) => @q0 (q2 q67)) :); (Transfer.doneBase q1 _ q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q69 :)
        exact Transfer.doneClose _ _ q71); clear p a mark_incident; intro p)
    have nm : mark ≠ fog := by decide
    refine ⟨Board.pair p nf nm h,?_,?_,Board.pair_push p nf nm h⟩
    · simp [Board.pair]
    · apply Board.count_mark; simp [Board.pair]
  have r := a.common_lower fresh (i := std i) (by (suffices q0 : ¬i = fog from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first Hue i) (@Transfer.tr_std ShelfModel.Stage.first Hue fog)
                                                      exact Transfer.finish _ _ (Transfer.tr_not _ _ q1) (fun (q2 : ShelfModel.Sample) => q0))); exact nf)
    mark_nf (by (suffices q0 : ¬i = mark from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first Hue i) (@Transfer.tr_std ShelfModel.Stage.first Hue mark)
                    exact Transfer.finish _ _ (Transfer.tr_not _ _ q1) (fun (q2 : ShelfModel.Sample) => q0))); exact h.ne)
  rw [count,e,f] at r
  simpa [ink] using r

theorem contrast (x) : (a.ink B x ⊓ a.ink R x).dim ≤ 12 * a.δ := by
  obtain ⟨s,fresh,count,e,f,state⟩ :
      ∃ s : Scene p, s.Fresh ∧ s.count = 0 ∧
        s.fill R = miss p B (std x) ∧
        s.fill B = miss p R (std x) ∧
        (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => (delta% ρ.2).n red = 0 ∧ (delta% ρ.2).n blue = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2))
          (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
          (NSA.fixed Stage) Transfer.Prog.empty p) s)) := by
    (suffices q0 : ∀ {p : Stage}, ∃ s, s.n fog = 0 ∧ Shape.count s.toShape = 0 ∧ Board.push s red (Stage.full p red) = Board.one p blue x ∧ Board.push s blue (Stage.full p blue) = Board.one p red x ∧ s.n red = 0 ∧ s.n blue = 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)
        have q35 := fun (q18 : ShelfModel.Stage) => have q33 := (fun (q19 : ShelfModel.Sample → Stage) (q20 : Rep q18 p q19) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q19
          (@Transfer.Prog.models_empty q18) q20 :); have q31 := (fun (q21 : ShelfModel.Sample → Hue) (q22 : Rep q18 B q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ B _ q21 q25 q22 :); have q29 := (fun
          (q23 : ShelfModel.Sample → Glyph) (q24 : Rep q18 (std x) q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Glyph) (NSA.fixed Glyph) _ (std x) _ q23 q26 q24 :); have q28 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.2)
          (fun ρ => Board.one ρ.1.1.2 ρ.1.2 ρ.2) _ q8 _ q27 (@Transfer.Prog.rep_readType q18 _ _ _ _ q25) :); (Transfer.doneBase q18 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Glyph) q29 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Hue) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stage) q33 :)
        have q59 := fun (q42 : ShelfModel.Stage) => have q57 := (fun (q43 : ShelfModel.Sample → Stage) (q44 : Rep q42 p q43) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q43
          (@Transfer.Prog.models_empty q42) q44 :); have q55 := (fun (q45 : ShelfModel.Sample → Hue) (q46 : Rep q42 R q45) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ R _ q45 q49 q46 :); have q53 := (fun
          (q47 : ShelfModel.Sample → Glyph) (q48 : Rep q42 (std x) q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Glyph) (NSA.fixed Glyph) _ (std x) _ q47 q50 q48 :); have q52 := (Transfer.Prog.fits _ (fun ρ => Board ρ.1.1.2)
          (fun ρ => Board.one ρ.1.1.2 ρ.1.2 ρ.2) _ q8 _ q51 (@Transfer.Prog.rep_readType q42 _ _ _ _ q49) :); (Transfer.doneBase q42 _ q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Glyph) q53 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Hue) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Stage) q57 :)
        have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q65 := (fun (q4 : Scene p) (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Board (q2 (q5.run i)))
          (q7 : Rep q5.stage q4 q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q8 _ q4 _ q6 q9 q7 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n fog = 0) _ _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Scene.count._proof_1 p q4) _ q10 :); have q13 := (Transfer.tr_eq _ _ (Scene.count q4) _ _ _ q12 (@Transfer.tr_std q5.stage ℝ 0) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p R) _
          (@Transfer.Prog.models_push _ _ _ _ _ R _ _ q9 (@Transfer.tr_std _ _ _)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ R _ (fun i => red) q10 (@Transfer.tr_std q5.stage Hue red) :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (width p R) _ (fun i => Stage.full (q2 (q5.run i)) red) q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p q4 R
          (width p R)) _ q16 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ _ q9 (@Transfer.tr_std _ _ _))
          (@Transfer.tr_std _ _ x)) :); have q37 := (Transfer.tr_eq _ _ (Scene.fill q4 R) (miss p B (std x)) _ _ q17 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (width._proof_1 p B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ _ q9
          (@Transfer.tr_std _ _ _)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ B _ (fun i => blue) q10 (@Transfer.tr_std q5.stage Hue blue) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _
          (width p B) _ (fun i => Stage.full (q2 (q5.run i)) blue) q39 q38 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p q4 B (width p B)) _ q40 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q59) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ R _ _ q9 (@Transfer.tr_std q5.stage Hue red)) (@Transfer.tr_std _ _ x)) :); have q61 := (Transfer.tr_eq _ _
          (Scene.fill q4 B) (miss p R (std x)) _ _ q41 q60 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.n red = 0 ∧ ρ.2.n blue = 0) _ _ q10 :); have q63 := (Transfer.tr_and _ _ _ _ q37 (Transfer.tr_and _ _ _ _ q61 q62) :);
          (Transfer.tr_and (Scene.Fresh q4) _ _ _ q11 (Transfer.tr_and _ _ _ _ q13 q63) :) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q66 :); have q68 := (@Transfer.tr_ex q1 q8 (fun i => Board (q2 i)) (fun s => Scene.Fresh s ∧ Scene.count s = 0 ∧ Scene.fill s R = miss p B
          (std x) ∧ Scene.fill s B = miss p R (std x) ∧ Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => ρ.2.n red = 0 ∧ ρ.2.n blue = 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q8
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s)) (fun i s => s.n fog = 0 ∧ Shape.count s.toShape = 0 ∧ Board.push s red (Stage.full (q2 i) red) = Board.one
          (q2 i) blue x ∧ Board.push s blue (Stage.full (q2 i) blue) = Board.one (q2 i) red x ∧ s.n red = 0 ∧ s.n blue = 0) q67 q65 :); have q70 := (Transfer.finish _ _ q68 (fun (q69 : ShelfModel.Sample) => @q0 (q2 q69)) :);
          (Transfer.doneBase q1 _ q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q71 :)
        exact Transfer.doneClose _ _ q73); clear p a contrast; intro p)
    have hr : red ≠ fog := by decide
    have hb : blue ≠ fog := by decide
    have h : Compat red x blue x := rfl
    have g := Board.pair_push p hr hb h
    exact ⟨_,rfl,Board.count_rb _ _ rfl rfl rfl,g.1,g.2,rfl,rfl⟩
  have r := a.common_upper fresh state
  rw [count,e,f] at r
  simpa [ink] using r

/-- Mark/blue intersection. Large leak against same-glyph red, small leak
against red for orthogonal glyphs. Uses mark dimension ~1,
mark intersections ~1 when compatible, and same-glyph red-blue
intersection ~0. -/
def point (x : Glyph) : V.Sub := a.ink M x ⊓ a.ink B x

theorem point_in (x) : a.point x ≤ a.sheet :=
  le_trans inf_le_left (a.ink_in _ _ mark_nf)

theorem diagonal (x) : a.signal - 20 * a.δ ≤ (a.point x).leak (a.ink R x) := by
  have h : a.signal - 8 * a.δ ≤ (a.point x).dim :=
    a.mark_incident (i := blue) (by decide) (show Compat blue x mark x from rfl)
  have k : (a.point x ⊓ a.ink R x).dim ≤ 12 * a.δ :=
    (Sub.dim_mono (inf_le_inf (show a.point x ≤ a.ink B x from inf_le_right) le_rfl)).trans
      (a.contrast x)
  rw [Sub.leak]; linarith only [h,k]

theorem off {x y} (h : Glyph.Orthogonal x y) :
    (a.point y).leak (a.ink R x) ≤ 11 * a.δ := by
  refine (Sub.leak_mono_left (show a.point y ≤ a.ink M y from inf_le_left) _).trans ?_
  have l : a.signal - 8 * a.δ ≤ (a.ink M y ⊓ a.ink R x).dim :=
    a.mark_incident (i := red) (by decide) h
  rw [Sub.leak]; linarith only [l,a.mark_bound y]

end Cube
end OAI.NumberTheory.EllipticRank.FW
