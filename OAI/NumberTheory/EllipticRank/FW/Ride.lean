-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FW.Cube
public import OAI.NumberTheory.EllipticRank.HX.Journey
public import OAI.NumberTheory.RankCircuits.Trop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Growth
variable {p : ((NSA.fixed Stage))}

def width (p : (fixed Stage)) (i : Color) : ℕˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × Hue) (fun ρ => ℕ) (fun ρ => Stage.full (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Hue) Color (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) i) (fixed ℕ) (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                         (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → Hue) (q5 : Rep q1 i q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Hue) Color _ i _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.full ρ.1.2 ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :);
                                                         (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q9 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q11 :)
                                                       exact Transfer.doneClose _ _ q13))

namespace Scene

variable (s : Scene p)

def fill (i : Color) : Scene p := s.push i (width p i)

@[simp] theorem push_zero (i) : s.push i 0 = s := by (suffices q0 : ∀ {p : Stage} (s : Board p) (i : Hue), Board.push s i 0 = s from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q19 := (fun (q4 : Reidx q1)
                                                           (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                           (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType
                                                           ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q9 q6 :); have q17 := (fun
                                                           (q7 : ShelfModel.Sample → Hue) (q8 : Rep q4.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q7 q10 q8 :); have q12 := (Transfer.Prog.models_push _
                                                           (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q11 (@Transfer.tr_std q4.stage ℕ 0) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s i 0) _ q12 :); have q15 := (fun
                                                           (q14 : ShelfModel.Sample) => @q0 (q2 (q4.run q14)) (q5 q14) (q7 q14) :); have q16 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (push s i 0) _ _ _ q13 q6) q15 :);
                                                           (Transfer.doneBase q4.stage _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q17 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                           (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q20 :);
                                                           (Transfer.discharge _ _ _ _ _ q21 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                                                         exact Transfer.doneClose _ _ q24); clear p s push_zero i; intro p s i); exact Board.push_zero ..

theorem push_add (i k l) : (s.push i k).push i l = s.push i (k+l) := by
  (suffices q0 : ∀ {p : Stage} (s : Board p) (i : Hue) (k l : ℕ), Board.push (Board.push s i k) i l = Board.push s i (k + l) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q38 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2)
        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q13 q6 :); have q36 := (fun (q7 : ShelfModel.Sample → Hue)
        (q8 : Rep q4.stage i q7) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q7 q14 q8 :); have q34 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q4.stage k q9) => have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ k _ q9 q15 q10 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s i k) _ q16 :); have q18 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) (push s i k) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Board.push (q5 i) (q7 i) (q9 i)) q13 q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q7 q18 q8 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q9 (@Transfer.Prog.models_empty q4.stage) q10 :); have q32 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q4.stage l q11) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q11 q19 q12 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p (push s i k) i l) _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ l _ q11 q22 q12 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k l) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + l) _ (fun i =>
        q9 i + q11 i) q15 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s i (k + l)) _ q25 :); have q27 := (Transfer.tr_eq _ _ (push (push s i k) i l) (push s i (k + l)) _ _ q21 q26 :); have q30 := (fun
        (q28 : ShelfModel.Sample) => @q0 (q2 (q4.run q28)) (q5 q28) (q7 q28) (q9 q28) (q11 q28) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q27 q30) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q36 :) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q39 :);
        (Transfer.discharge _ _ _ _ _ q40 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q41 :)
      exact Transfer.doneClose _ _ q43); clear p s push_add i k l; intro p s i k l); exact Board.push_add ..

theorem push_comm (i k j l) : (s.push i k).push j l = (s.push j l).push i k := by
  (suffices q0 : ∀ {p : Stage} (s : Board p) (i : Hue) (k : ℕ) (j : Hue) (l : ℕ), Board.push (Board.push s i k) j l = Board.push (Board.push s j l) i k from (by
      set_option backward.isDefEq.respectTransparency false in
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q42 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2)
        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q15 q6 :); have q40 := (fun (q7 : ShelfModel.Sample → Hue)
        (q8 : Rep q4.stage i q7) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q7 q16 q8 :); have q38 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q4.stage k q9) => have q18 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ k _ q9 q17 q10 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s i k) _ q18 :); have q20 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p) (push s i k) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Board.push (q5 i) (q7 i) (q9 i)) q15 q19 :); have q36 := (fun (q11 : ShelfModel.Sample → Hue) (q12 : Rep q4.stage j q11) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ q11 q20 q12 :); have q34 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q4.stage l q13) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ l _ q13 q21 q14 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p (push s i k) j l) _ q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s j l) _
        (@Transfer.Prog.models_push _ _ _ _ _ l _ q13 (@Transfer.Prog.models_push _ _ _ _ _ j _ q11 q16 q12) q14) :); have q25 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType
        ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (push s j l)
        (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Board.push (q5 i) (q11 i) (q13 i)) q15 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q7 q25 q8 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ q9 q26 q10 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p (push s j l) i k) _ q27 :); have q29 := (Transfer.tr_eq _ _ (push (push s i k) j l) (push (push s j l) i k) _ _ q23 q28 :);
        have q32 := (fun (q30 : ShelfModel.Sample) => @q0 (q2 (q4.run q30)) (q5 q30) (q7 q30) (q9 q30) (q11 q30) (q13 q30) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q40 :) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q43 :); (Transfer.discharge _ _ _ _ _ q44 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q45 :)
      exact Transfer.doneClose _ _ q47); clear p s push_comm i k j l; intro p s i k j l); exact Board.push_comm ..

theorem push_fixed (i k) (h : ¬s.Pending i) : s.push i k = s := by
  (suffices q0 : ∀ {p : Stage} (s : Board p) (i : Hue), ¬s.n i < Stage.full p i → ∀ (k : ℕ), Board.push s i k = s from (by
      set_option backward.isDefEq.respectTransparency false in
      have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2)
        (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q9 q6 :); have q30 := (fun (q7 : ShelfModel.Sample → Hue)
        (q8 : Rep q4.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q7 q10 q8 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q11 :); have q28 := (fun
        (q13 : Reidx q4.stage) (q14 : ∀ (i : ShelfModel.Sample), ¬(q5 (q13.run i)).n (q7 (q13.run i)) < Stage.full (q2 (q4.run (q13.run i))) (q7 (q13.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
        (fun i => q2 (q4.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q4) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
        (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ (fun i => q5 (q13.run i)) q17 (@Rep.reidx _ _ _ s q5 q6 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Hue) Color _ i _ (fun i => q7 (q13.run i)) q18 (Rep.reidx q8 q13) :); have q26 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage k q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s i k) _ q20 :); have q22 := (Transfer.tr_eq _ _ (push s i k) _ _ _ q21 (@Rep.reidx _ _ _ s q5 q6 q13) :); have q24 := (fun
        (q23 : ShelfModel.Sample) => q0 _ _ (q14 q23) (q15 q23) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q22 q24) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q26 :) :);
        (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (Pending s i) _ q12) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q30 :) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q33 :); (Transfer.discharge _ _ _ _ _ q34 q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q35 :)
      exact Transfer.doneClose _ _ q37); clear p s push_fixed i k h; intro p s i h k); apply Board.push_self; exact le_antisymm (s.le _) (not_lt.mp h)

theorem push_pending (i k j) (ne : j ≠ i) :
    (s.push i k).Pending j ↔ s.Pending j := by
  (suffices q0 : ∀ (j i : Hue), ¬j = i → ∀ {p : Stage} (s : Board p) (k : ℕ), (Board.push s i k).n j < Stage.full p j ↔ s.n j < Stage.full p j from (by
      set_option backward.isDefEq.respectTransparency false in
      have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Hue) (q3 : Rep q1 j q2) => have q37 := (fun (q4 : ShelfModel.Sample → Hue) (q5 : Rep q1 i q4) => have q6 := (Transfer.tr_not _ _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q36 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), ¬q2 (q7.run i) = q4 (q7.run i)) => have q34 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q7.stage p q9) =>
        have q31 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Board (q9 (q11.run i))) (q13 : Rep q11.stage s q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run i))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q12 q16 q13 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q4 (q7.run (q11.run i))) q17 (Rep.reidx
        (Rep.reidx q5 q7) q11) :); have q29 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q11.stage k q14) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q14 q18 q15 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 p s i k) _ q19 :); have q21 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
        (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (push s i k) (fun i => ⟨PUnit.unit, q9
        (q11.run i)⟩) (fun i => Board.push (q12 i) (q4 (q7.run (q11.run i))) (q14 i)) q16 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i => q2 (q7.run (q11.run i))) q21 (Rep.reidx
        (Rep.reidx q3 q7) q11) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q22 :); have q24 := (Transfer.tr_iff (Pending (push s i k) j) (Pending s j) _ _ q23
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q17 (Rep.reidx (Rep.reidx q3 q7) q11))) :); have q27 := (fun (q25 : ShelfModel.Sample) => @q0 _ _ (q8 (q11.run q25)) (q9 (q11.run q25)) (q12 q25)
        (q14 q25) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q24 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q29 :) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q32 :); (Transfer.discharge _ _ _ _ _ q33 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage Type Stage) q34 :) :); (Transfer.dischargeProof _ _ _ ne _ q6 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q39 :)
      exact Transfer.doneClose _ _ q41); clear p s push_pending i k j ne; intro j i ne p s k); rw [Board.push_off _ _ _ _ ne]

theorem fill_comm (i j) : (s.fill i).fill j = (s.fill j).fill i := s.push_comm ..

end Scene

namespace Cube

variable (a : Cube p V)

def N (_a : Cube p V) := pop p G


set_option maxHeartbeats 4000000 in
theorem width_bound (p : (NSA.fixed Stage)) (i : Color) :
    0 ≤ (width p i : ℝˢ) ∧ (width p i : ℝˢ) ≤ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ)
      (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                     (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q4
                                                     (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                   exact Transfer.doneClose _ _ q8)))^140 := by
  (suffices q0 : ∀ (x3 : Stage), ∀ (x4 : Hue), @And (@LE.le ℝ _ 0 (Nat.cast (Stage.full x3 x4))) (Nat.cast (Stage.full x3 x4) ≤ Stage.N x3 ^ 140) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @hnatCast._proof_1 ℝ Real.instNatCast (width p i)
      have q20 := fun (q8 : ShelfModel.Stage) => have q18 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q9
        (@Transfer.Prog.models_empty q8) q10 :); have q16 := (fun (q11 : ShelfModel.Sample → Hue) (q12 : Rep q8 i q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _
        (fun ρ => ℕ) (fun ρ => Stage.full ρ.1.2 ρ.2) _ (NSA.fixed ℕ) _ q14 (@Transfer.tr_std q8 Type ℕ) :); (Transfer.doneBase q8 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Hue) q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q18 :)
      have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Stage) (q28 : Rep q26 p q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q27
        (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q29 (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Stage) q31 :)
      have q34 := Transfer.doneClose _ _ q33
      let q35 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ) q34
      have q36 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 140 q35
      have q47 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (NSA.fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q45 := (fun
        (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (NSA.fixed ℝ) _ q35 _ (fun i => Stage.N (q2 i)) (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_read q1 _ _ _ _ _ q34 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ p _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q43 := (fun (q4 : ShelfModel.Sample → Hue) (q5 : Rep q1 i q4) =>
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ (@Transfer.Prog.models_push q1 _ _ _ _ i _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ p _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (width p i) _ (fun i => Stage.full (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (NSA.fixed ℝ) _
        (hnatCast (width p i)) _ (fun i => Nat.cast (Stage.full (q2 i) (q4 i))) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q22) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (NSA.fixed ℝ) _ (hnatCast (width p i)) _ (fun i => Nat.cast (Stage.full (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q22) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (NSA.fixed ℝ) _ (q35 ^ 140) _ (fun i => Stage.N (q2 i) ^ 140) q25 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q37) :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 (q2 q40) (q4 q40) :); have q42 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q24 q39) q41 :); (Transfer.doneBase q1 _ q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q45 :)
      exact Transfer.doneClose _ _ q47); clear p i; intro p i)
  exact ⟨by positivity,by rw [← p.cast_spec]; exact_mod_cast p.full_hi i⟩

include a in
theorem mod_width (i : Color) : G.Mod (width p i) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (width p i)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (NSA.fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q7
     (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stage) q11 :)
   have q14 := Transfer.doneClose _ _ q13
   let q15 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ) q14
   let q16 := Tropic.Step.one q4
   have q17 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q15 q16) (@Iff.refl _) (@big G kx C p V a)
   have q18 := Tropic.Step.cmp_link q4 (Scale.v G) q15 q16 (@mod_n G kx C p V a) (Tropic.Step.cmp_z _ _ _ _ q17)
   let q19 := q15 ^ 140
   let q20 := Tropic.Op.sub q4 q2 q19
   let q21 : (Tropic.Basis q4) := { base := 565, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q2) (Tropic.fork q4 2 (fun h => q15) (Tropic.fork q4 3 (fun h => q19) fun h => q20)) }
   have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 0 q16 565 rfl rfl)
   have q23 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q22)
   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q23 139) _ (@Tropic.Mag.times q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ _ q15 _ (@Tropic.spot_intro q4 q21 2 q15 565 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 0 q16 565 rfl rfl)
     (@mod_n G kx C p V a) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rootMark q4 _)) 140)
   have q27 := @Iff.mp _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q2 q19) (@And.right _ _ (@width_bound p i))
   have q28 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q21 4 q20 565 rfl rfl) q27
   have q38 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 565 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 565 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 565 0))) 139) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 565 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 565 2)))) 140)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 565 2)) 140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 565 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 565 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 565 1))))))) 565 rfl rfl
   have q40 := fun (q1 : ¬Scale.Mod G q2) => have q33 := (fun (q31 : Tropic.Good q4 true true q2) => have q32 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast (width p i)) q31 :); (Tropic.Step.cmp_z q4 (Scale.v G) q2 q16 q1 q32 :) :);
     have q35 := (fun (q25 : ¬Tropic.Cmp q4 q5 q2 q19) => have q26 := (Tropic.Lin.ofSmall q4 q21 true q2 true q19 (Tropic.Pack.spot (Nat.pow 565 3)) (Tropic.spot_intro q4 q21 3 q19 565 rfl rfl) q25 :);
     have q29 := (Tropic.Lin.plus q4 q21 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 565 3))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 565 4))) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q4 q21 _ q2 _ (@Tropic.Lin.radd q4 q21 q20 _ (@Tropic.spot_intro q4 q21 4 q20 565 rfl rfl) q19 _ (Tropic.spot_intro q4 q21 3 q19 565 rfl rfl) q2 _ (Tropic.spot_intro q4 q21 1 q2 565 rfl rfl)
     (@Tropic.Op.subRow q4 q2 q19))) _ q29 :); (Tropic.Lin.finish q4 q21 true q2 true (Tropic.Pack.spot (Nat.pow 565 1)) (Tropic.spot_intro q4 q21 1 q2 565 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 565 4)) (Tropic.Pack.spot (Nat.pow 565 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 565 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 565 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 565 4))))) q30 0 (@Tropic.checked q4 q21 _ 565 rfl rfl) q33 :) :); have q36 := (Tropic.Mag.weak q4 q21 (Scale.v G) q5 q2 (Tropic.Pack.spot (Nat.pow 565 1)) (Tropic.spot_intro q4 q21 1 q2 565 rfl rfl) q19 (Tropic.Pack.spot
     (Nat.pow 565 3)) (Tropic.spot_intro q4 q21 3 q19 565 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q16 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q37 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 q21 _ _ (@Tropic.Mag.ofPow q4 q21 q15 _ (@Tropic.spot_intro q4 q21 2 q15 565 rfl rfl) q19 _ (@Tropic.spot_intro q4 q21 3 q19 565 rfl rfl) 140 rfl (Tropic.Step.cmp_z _ _ _ _ q17))) _ q36 :);
     have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q16 565 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 565 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q24 _ q37) q38 :); (Tropic.Mag.finish _ _ q39 :)
   exact Classical.byContradiction q40)

theorem stage_pos (p : (NSA.fixed Stage)) : 0 < (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ)
  (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                       (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q4
                                                       (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                                     exact Transfer.doneClose _ _ q8))) := by (suffices q0 : ∀ (p : Stage), 0 < Stage.N p from (by
                                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                                  have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) =>
                                                                                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q6 (@Transfer.Prog.models_empty q5) q7 :);
                                                                                                    have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :);
                                                                                                    (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q10 :)
                                                                                                  have q15 := Transfer.doneClose _ _ q12
                                                                                                  have q22 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (NSA.fixed ℝ) _ 0 _ (fun i => 0)
                                                                                                    (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q20 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) =>
                                                                                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                    have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                                                    (NSA.fixed ℝ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                    Stage) (NSA.fixed Stage) Transfer.Prog.empty p) (NSA.fixed ℝ) q15) _ (fun i => Stage.N (q2 i)) q4 q14 :);
                                                                                                    have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun
                                                                                                    (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :);
                                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q20 :)
                                                                                                  exact Transfer.doneClose _ _ q22); clear p; intro p); exact p.N_pos

theorem size : 1 ≺ a.N ∧ 0 < a.N := by
  unfold N pop
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q3 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p
                      have q4 := pop._proof_1 p
                      let q5 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q3 (NSA.fixed ℝ) q4
                      let q6 := Scale.res G q5
                      have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                      have q17 := fun (q10 : ShelfModel.Stage) => have q15 := (fun (q11 : ShelfModel.Sample → Stage) (q12 : Rep q10 p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q11
                        (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q13 (@Transfer.tr_std q10 Type ℝ) :); (Transfer.doneBase q10 _ q14 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Stage) q15 :)
                      have q18 := Transfer.doneClose _ _ q17
                      let q19 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q3 (NSA.fixed ℝ) q18
                      let q20 := Scale.R.val q6
                      have q24 := fun (q22 : Tropic.Good q9 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q9 true true q19) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q19) (stage_pos p) (Tropic.Step.of_zero q9 q19 true q22)
                      let q25 := Tropic.Step.one q9
                      have q26 := Tropic.Step.cmp_link q9 (Scale.v G) q19 q25 (@mod_n G kx C p V a) q24
                      let q30 := Tropic.Step.two q9
                      let q32 := Tropic.Step.cost q9 2
                      let q33 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q5 - q20) (Tropic.fork q9 1 (fun h => q25) fun h => q19)) (Tropic.fork q9 3 (fun h => q20) (Tropic.fork q9 4 (fun h =>
                        q32) fun h => 2)) }
                      have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl)
                      have q35 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q34)
                      have q39 := fun (q37 : Tropic.Good q9 false false q32) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                      have q42 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q33 5 2 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
                      have q43 := Tropic.Lin.ofZero q9 q33 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2))))
                        (Tropic.Lin.rzNeg _ _ _ q42)
                      have q46 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q9 2)
                      have q48 := fun (q41 : ¬Tropic.Cmp q9 q30 2 q25) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) q41 :); have q45 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 7 1))) q44 2 :); (Tropic.Lin.finish q9 q33 true 2 true (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro q9 q33 5 2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 7 1))) 2)) (Tropic.Lin.plus _ _ _ _ _ q43 _ q45) 0 (@Tropic.checked q9 q33 _ 7 rfl rfl) q46 :)
                      have q51 := fun (q49 : Tropic.Good q9 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q9 2) (Tropic.Step.of_zero _ _ true q49)
                      have q52 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 5 2 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) (Classical.byContradiction q48) q51 (Tropic.Mag.rootMark q9 q30)
                      have q58 := fun (q36 : ¬Tropic.Cmp q9 q30 q32 q25) => have q40 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q9 q33 4 q32 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 5 2 7 rfl rfl) (Tropic.Step.cost_ub _ _ q36) q39
                        (Tropic.Mag.rootMark q9 q30) :); have q53 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q40 _ q52) :); have q54 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q33 4 q32 7 rfl rfl) _ q53
                        (@Tropic.checked q9 q33 _ 7 rfl rfl) :); have q55 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q9 q33 4 q32 7 rfl rfl) q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q34) _ q55 :);
                        have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 4 q32 7 rfl rfl) q36 q26 _ q56 (@Tropic.checked q9 q33 _ 7 rfl rfl) :);
                        (Tropic.Mag.finish _ _ q57 :)
                      have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 4 q32 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) (Classical.byContradiction q58) q39 (Tropic.Mag.rootMark q9 q30)
                      have q60 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 4 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q59) (@Tropic.checked q9 q33 _ 7 rfl rfl)
                      have q63 := @Iff.mp _ (¬Tropic.Cmp q9 q30 q19 q25) (@Iff.refl _) (@big G kx C p V a)
                      have q64 := Tropic.checked q9 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                      have q73 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q25 (q5 - q20)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (@mod_n G kx C p V a))
                      have q74 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 q19 7 rfl rfl) q63 q26
                      have q76 := Tropic.checked q9 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                      have q78 := fun (q1 : ¬Much 2 1 q6) => have q28 := (fun (q27 : ¬Grow 2 q6 1) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q29 := (@Iff.mp _ (Tropic.Cmp q9 2 q20 q25) (@RTrop.grow G 2 q6 1)
                        (Classical.byContradiction q28) :); have q66 := (fun (q21 : Tropic.Promo q9 true q19 q20) => have q31 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q24 :);
                        have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 3 q20 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) q29 q31 q60 :); have q62 := (Tropic.Mag.weak _ _ _ q30 _ _
                        (Tropic.spot_intro q9 q33 2 q19 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 3 q20 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21) q24 (Tropic.Mag.rootMark q9 q30) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 q19 7 rfl rfl) q63 q26 _ (Tropic.Mag.plus _ _ _ _ q61 _ q62) q64 :); (Tropic.Mag.finish _ _ q65 :) :);
                        have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 3 q20 7 rfl rfl) q66 :); have q71 := (fun (q7 : ¬Tropic.Promo q9 true q19 (q5 - q20)) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 7 3))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (@Tropic.Lin.ofNotPromo q9 q33 q19 _ _ _ (@Tropic.spot_intro q9 q33 0 _ 7 rfl rfl) q7) :);
                        have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 _ _ q19 _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 0 _ 7 rfl rfl) q20 _ (@Tropic.spot_intro q9 _ 3 q20 7 rfl rfl) q19 _
                        (@Tropic.spot_intro q9 _ 2 q19 7 rfl rfl) (@Tropic.Op.subRow q9 q19 q20))) _ q68 :); (Tropic.Lin.finish q9 q33 true q19 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q9 _ 2 q19 7 rfl rfl)
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q69 0 (@Tropic.checked q9 q33 _ 7 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q19) (stage_pos p)) :) :);
                        have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.weak q9 q33 _ q30 q19 _ (Tropic.spot_intro q9 q33 2 q19 7 rfl rfl) _ _
                        (Tropic.spot_intro q9 q33 0 (q5 - q20) 7 rfl rfl) q72 q24 (@Tropic.Mag.twoMark q9 _)) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 (q5 - q20) 7 rfl rfl) _ _
                        (Tropic.spot_intro q9 q33 1 q25 7 rfl rfl) q73 (Tropic.Step.cmp_link _ q30 _ _ q72 q24) _ q75 q76 :); (Tropic.Mag.finish _ _ q77 :)
                      exact Classical.byContradiction q78)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p
                      have q3 := pop._proof_1 p
                      let q4 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q2 (NSA.fixed ℝ) q3
                      let q5 := Scale.res G q4
                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                      have q16 := fun (q9 : ShelfModel.Stage) => have q14 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q10
                        (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q12 (@Transfer.tr_std q9 Type ℝ) :); (Transfer.doneBase q9 _ q13 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q14 :)
                      have q17 := Transfer.doneClose _ _ q16
                      let q18 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q2 (NSA.fixed ℝ) q17
                      let q19 := Scale.R.val q5
                      have q23 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q4 - q19) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q18) fun h => q19) }) 3 q19 7 rfl rfl
                      have q25 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q4 - q19) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q18) fun h => q19) }) 0 (q4 - q19) 7 rfl rfl
                      have q33 := fun (q31 : Tropic.Good q8 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q8 true true q18) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q18) (stage_pos p) (Tropic.Step.of_zero q8 q18 true q31)
                      have q35 := Tropic.Step.cmp_link q8 (Scale.v G) q18 (Tropic.Step.one q8) (@mod_n G kx C p V a) q33
                      have q36 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q4 - q19) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q18) fun h => q19) }) 1
                        (Tropic.Step.one q8) 7 rfl rfl
                      have q37 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q4 - q19) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q18) fun h => q19) }) 2 q18 7 rfl rfl
                      have q38 := @Iff.mp _ (¬Tropic.Cmp q8 (Tropic.Step.two q8) q18 (Tropic.Step.one q8)) (@Iff.refl _) (@big G kx C p V a)
                      have q39 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q36 _ _ q37 q38 q35
                      have q42 := fun (q1 : ¬0 < q5) => have q22 := (fun (q20 : ¬Tropic.Good q8 true true q19) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q5) (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 _ q19) q20)) :);
                        have q24 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q23 (Classical.byContradiction q22) :); have q29 := (fun (q6 : ¬Tropic.Promo q8 true q18 (q4 - q19)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 7 3))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q6) :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q18 _
                        (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 0 _ 7 rfl rfl) q19 _ (@Tropic.spot_intro q8 _ 3 q19 7 rfl rfl) q18 _ (@Tropic.spot_intro q8 _ 2 q18 7 rfl rfl) (@Tropic.Op.subRow q8 q18 q19))) _ q26 :);
                        (Tropic.Lin.finish q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q4 - q19) fun h => Tropic.Step.one q8) (Tropic.fork q8 2 (fun h => q18) fun h => q19) }) true q18 true (Tropic.Pack.spot
                        (Nat.pow 7 2)) (@Tropic.spot_intro q8 _ 2 q18 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q27 0 (@Tropic.checked q8 _ _ 7 rfl rfl) (@Iff.mp _ _
                        (@Tropic.Op.ltNot q8 _ q18) (@stage_pos p)) :) :); have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :); have q34 := (Tropic.Step.cmp_link _ (Tropic.Step.two q8) _ _ q30 q33 :);
                        have q40 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q8) _ _ q37 _ _ q25 q30 q33 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                        (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (@mod_n G kx C p V a))) q34 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40)
                        (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :)
                      exact Classical.byContradiction q42))

set_option maxHeartbeats 4000000 in
theorem size_width (i : Color) : G.res (width p i) ≤ a.N ^ 141 := by
  unfold N pop; (set_option backward.isDefEq.respectTransparency false in
                 let q2 : (Hy ℝ) := hnatCast (width p i)
                 let q3 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p
                 have q4 := pop._proof_1 p
                 let q5 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q3 (NSA.fixed ℝ) q4
                 let q6 := Scale.res G q5
                 have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                 have q17 := fun (q10 : ShelfModel.Stage) => have q15 := (fun (q11 : ShelfModel.Sample → Stage) (q12 : Rep q10 p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (NSA.fixed Stage) _ p _ q11
                   (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (NSA.fixed ℝ) _ q13 (@Transfer.tr_std q10 Type ℝ) :); (Transfer.doneBase q10 _ q14 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Stage) q15 :)
                 have q18 := Transfer.doneClose _ _ q17
                 let q19 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) q3 (NSA.fixed ℝ) q18
                 let q20 := Scale.R.val q6
                 let q23 := Tropic.Step.one q9
                 have q26 := fun (q24 : Tropic.Good q9 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q9 true true q19) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q19) (stage_pos p) (Tropic.Step.of_zero q9 q19 true q24)
                 have q27 := Tropic.Step.cmp_link q9 (Scale.v G) q19 q23 (@mod_n G kx C p V a) q26
                 let q28 := Scale.R.val (Scale.res G q2)
                 let q29 := q20 ^ 141
                 let q30 := q19 ^ 140
                 let q31 := q2 - q28
                 let q32 : (Tropic.Basis q9) := { base := 853, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q5 - q20) fun h => q23) (Tropic.fork q9 2 (fun h => q19) (Tropic.fork q9 3 (fun h => q20) fun h =>
                                                    Tropic.Op.sub q9 q28 q29))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => q29) (Tropic.fork q9 6 (fun h => q28) fun h => q30)) (Tropic.fork q9 8 (fun h => Tropic.Op.sub q9 q2 q30)
                   (Tropic.fork q9 9 (fun h => q2) fun h => q31))) }
                 have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q32 1 q23 853 rfl rfl)
                 have q34 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q33)
                 have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q34 139) _ (@Tropic.Mag.times q9 q32 _ _ (@Tropic.Mag.weak q9 q32 _ _ q19 _ (@Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) q23 _
                   (Tropic.spot_intro q9 q32 1 q23 853 rfl rfl) (@mod_n G kx C p V a) q26 (@Tropic.Mag.rootMark q9 _)) 140)
                 let q37 := Tropic.Step.two q9
                 have q39 := Tropic.spot_intro q9 q32 8 (Tropic.Op.sub q9 q2 q30) 853 rfl rfl
                 have q40 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q2 q30)) (Tropic.Op.leSub q9 q2 q30) (@And.right _ _ (@width_bound p i))
                 have q51 := fun (q22 : ¬Tropic.Cmp q9 (Scale.v G) q2 q23) => have q45 := (fun (q43 : Tropic.Good q9 true true q2) => have q44 := (Tropic.Step.sign_zero q9 q2 (trop_hnatCast (width p i)) q43 :);
                   (Tropic.Step.cmp_z _ _ _ _ q22 q44 :) :); have q47 := (fun (q36 : ¬Tropic.Cmp q9 q37 q2 q30) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q32 7 q30 853 rfl rfl) q36 :);
                   have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 7))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q39 q40) :);
                   have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q32 _ q2 _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 8 _ 853 rfl rfl) q30 _ (Tropic.spot_intro q9 q32 7 q30 853 rfl rfl) q2 _
                   (Tropic.spot_intro q9 q32 9 q2 853 rfl rfl) (@Tropic.Op.subRow q9 q2 q30))) _ q41 :); (Tropic.Lin.finish q9 q32 true q2 true (Tropic.Pack.spot (Nat.pow 853 9)) (Tropic.spot_intro q9 q32 9 q2 853 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 8)) (Tropic.Pack.spot (Nat.pow 853 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 853 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 8))))) q42 0 (@Tropic.checked q9 q32 _ 853 rfl rfl) q45 :) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 9 q2 853 rfl rfl) _ _
                   (Tropic.spot_intro q9 q32 7 q30 853 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q32 _ _
                   (@Tropic.Mag.ofPow q9 q32 q19 _ (@Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) q30 _ (@Tropic.spot_intro q9 q32 7 q30 853 rfl rfl) 140 rfl q26)) _ q48 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (@Tropic.spot_intro q9 _ 1 q23 853 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 9 q2 853 rfl rfl) q22 q27 _ (Tropic.Mag.plus _ _ _ _ q35 _ q49) (@Tropic.checked q9 q32 _ 853 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
                 have q52 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q51)
                 have q53 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q23 q31) (@Iff.refl _) q52
                 have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q32 _ _ q39 q30 _ (Tropic.spot_intro q9 q32 7 q30 853 rfl rfl) q2 _ (Tropic.spot_intro q9 q32 9 q2 853 rfl rfl) (@Tropic.Op.subRow q9 q2 q30)) _
                   (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 q31 _ (@Tropic.spot_intro q9 q32 10 q31 853 rfl rfl) q28 _ (Tropic.spot_intro q9 q32 6 q28 853 rfl rfl) q2 _ (Tropic.spot_intro q9 q32 9 q2 853 rfl rfl)
                   (@Tropic.Op.subRow q9 q2 q28)))
                 have q63 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzNeg q9 q32 _ (@Tropic.Lin.radd q9 q32 _ _ (@Tropic.spot_intro q9 q32 4 _ 853 rfl rfl) q29 _ (Tropic.spot_intro q9 q32 5 q29 853 rfl rfl) q28 _
                   (Tropic.spot_intro q9 q32 6 q28 853 rfl rfl) (@Tropic.Op.subRow q9 q28 q29)))
                 have q82 := @Iff.mp _ (¬Tropic.Cmp q9 q37 q19 q23) (@Iff.refl _) (@big G kx C p V a)
                 have q83 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 853 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 853 3)) 141) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 5))))) (Tropic.Pack.plus
                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 853 2)) 140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 7)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 3))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 2)))) 141) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 853 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 6)))))))) 853 rfl rfl
                 have q95 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q33) 140
                 have q106 := Tropic.spot_intro q9 q32 0 (q5 - q20) 853 rfl rfl
                 have q107 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q23 (q5 - q20)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (@mod_n G kx C p V a))
                 have q108 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q9 q32 1 q23 853 rfl rfl) _ _ (Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) q82 q27
                 have q110 := Tropic.checked q9 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 853 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 2)))))) 853 rfl rfl
                 have q112 := fun (q1 : (¬Scale.res G q2 ≤ q6 ^ 141 :)) => have q67 := (fun (q65 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q28 q29)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q28 q29)
                   (@Tropic.Step.sign_cover q9 _ q65))) :); have q68 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q9 q32 4 _ 853 rfl rfl) (Classical.byContradiction q67) :); have q99 := (fun
                   (q21 : Tropic.Promo q9 true q19 q20) => have q57 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q26 :); have q58 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q32 3 q20 853 rfl rfl) _ _
                   (Tropic.spot_intro q9 q32 5 q29 853 rfl rfl) _ rfl q57 :); have q59 := (Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q58) :); have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.ofUnit q9 q32 q37 _
                   (@Tropic.Mag.ofPow q9 q32 q19 _ (Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) q30 _ (Tropic.spot_intro q9 q32 7 q30 853 rfl rfl) 140 rfl q26)) :); have q61 := (Tropic.Mag.plus _ _ _ _
                   (Tropic.Mag.ofUnit _ _ q37 _ q33) _ q60 :); have q72 := (fun (q70 : Tropic.Good q9 true true q29) => Tropic.Step.promo_sign _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.pow_odd q9 q20 q29 70 rfl _) q70) :); have q74 := (fun
                   (q62 : ¬Tropic.Promo q9 true q29 q28) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 6 q28 853 rfl rfl) q62 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 853 6))) q64 (Tropic.Pack.spot (Nat.pow 853 4)) q68 :); (Tropic.Lin.finish q9 q32 true q29 true (Tropic.Pack.spot (Nat.pow 853 5)) (Tropic.spot_intro q9 q32 5 q29 853 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 4)) (Tropic.Pack.spot (Nat.pow 853 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 853 6))) (Tropic.Pack.spot (Nat.pow 853 4)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q69) 0 (@Tropic.checked q9 q32 _ 853 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _
                   (Classical.byContradiction q74) :); have q78 := (fun (q76 : Tropic.Good q9 false false q29) => Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q21) q26 (@Iff.mp _ _
                   (@Tropic.Step.pow_zero_link q9 q20 q29 140 rfl) q76) :); have q79 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q9 q32 5 q29 853 rfl rfl) _ _ (Tropic.spot_intro q9 q32 6 q28 853 rfl rfl) q75 q78
                   (Tropic.Mag.rootMark q9 q37) :); have q85 := (fun (q56 : Tropic.Cmp q9 q37 q28 q30) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q32 6 q28 853 rfl rfl) _ _
                   (Tropic.spot_intro q9 q32 7 q30 853 rfl rfl) q56 (Tropic.Step.cmp_link _ q37 _ _ q75 q78) (Tropic.Mag.rootMark q9 q37) :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q32 q37 _
                   (@Tropic.Mag.weak q9 q32 q37 q37 q19 _ (Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) q20 _ (Tropic.spot_intro q9 q32 3 q20 853 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q21) q26 (@Tropic.Mag.rootMark q9 q37)) 141) _
                   (Tropic.Mag.plus _ _ _ _ q79 _ q80) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q32 1 q23 853 rfl rfl) _ _ (Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) q82 q27 _
                   (Tropic.Mag.plus _ _ _ _ q61 _ q81) q83 :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q32 7 q30 853 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.ofZero _ _ true q28 _ q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 7))) q86 :); have q90 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q74) :); have q92 := (fun
                   (q54 : ¬Tropic.Promo q9 false q28 q31) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 10 q31 853 rfl rfl) q54 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 853 8))) (@Tropic.Lin.ofGood q9 q32 _ q28 _ _ _ q39 q40) (Tropic.Pack.spot (Nat.pow 853 10)) q88 :); (Tropic.Lin.finish q9 q32 true q28 true (Tropic.Pack.spot (Nat.pow 853 6))
                   (Tropic.spot_intro q9 q32 6 q28 853 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 8)) (Tropic.Pack.spot (Nat.pow 853 7)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 10)) (Tropic.Pack.spot (Nat.pow 853 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 853 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 8))) (Tropic.Pack.spot (Nat.pow 853 10))))
                   (Tropic.Lin.plus _ _ _ _ _ q87 _ q89) 0 (@Tropic.checked q9 q32 _ 853 rfl rfl) q90 :) :); have q93 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92) :); have q94 := (Tropic.Step.cmp_link _ q37 _ _ q93
                   (Tropic.Step.cmp_link _ q37 _ _ q75 q78) :); have q96 := (Tropic.Mag.plus _ _ _ _ q95 _ (@Tropic.Mag.plus q9 q32 _ _ (@Tropic.Mag.ofUnit q9 q32 _ _ (Tropic.Mag.negUnit _ _ _ q58)) _ (@Tropic.Mag.times q9 q32 _ _
                   (@Tropic.Mag.strong q9 q32 _ q37 q23 _ (Tropic.spot_intro q9 q32 1 q23 853 rfl rfl) q19 _ (Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) q82 q27) 141)) :); have q97 := (Tropic.Mag.plus _ _ _ _ q96 _
                   (@Tropic.Mag.plus q9 q32 _ _ (@Tropic.Mag.times q9 q32 _ _ (@Tropic.Mag.weak q9 q32 _ q37 q19 _ (Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) q20 _ (Tropic.spot_intro q9 q32 3 q20 853 rfl rfl)
                   (Tropic.Step.promo_cmp _ _ _ _ q21) q26 (Tropic.Mag.twoMark q9 (Scale.v G))) 141) _ (@Tropic.Mag.plus q9 q32 _ _ (@Tropic.Mag.weak q9 q32 _ q37 q29 _ (Tropic.spot_intro q9 q32 5 q29 853 rfl rfl) q28 _
                   (Tropic.spot_intro q9 q32 6 q28 853 rfl rfl) q75 q78 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q32 _ q37 q28 _ (Tropic.spot_intro q9 q32 6 q28 853 rfl rfl) q31 _
                   (Tropic.spot_intro q9 q32 10 q31 853 rfl rfl) q93 (Tropic.Step.cmp_link _ q37 _ _ q75 q78) (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (@Tropic.spot_intro q9 _ 10 _ 853 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 1 _ 853 rfl rfl) q53 q94 _ q97 (@Tropic.checked q9 q32 _ 853 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :);
                   have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q32 3 q20 853 rfl rfl) q99 :); have q104 := (fun (q7 : ¬Tropic.Promo q9 true q19 (q5 - q20)) => have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 853 3))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 0))) (@Tropic.Lin.ofNotPromo q9 q32 q19 _ _ _ (@Tropic.spot_intro q9 q32 0 _ 853 rfl rfl) q7) :);
                   have q102 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 _ _ q19 _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 0 _ 853 rfl rfl) q20 _ (@Tropic.spot_intro q9 _ 3 q20 853 rfl rfl) q19 _
                   (@Tropic.spot_intro q9 _ 2 q19 853 rfl rfl) (@Tropic.Op.subRow q9 q19 q20))) _ q101 :); (Tropic.Lin.finish q9 q32 true q19 true (Tropic.Pack.spot (Nat.pow 853 2)) (@Tropic.spot_intro q9 _ 2 q19 853 rfl rfl)
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 853 0)) (Tropic.Pack.spot (Nat.pow 853 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 853 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 853 0))))) q102 0 (@Tropic.checked q9 q32 _ 853 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q19) (stage_pos p)) :) :);
                   have q105 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104) :); have q109 := (Tropic.Mag.plus _ _ _ _ q108 _ (@Tropic.Mag.weak q9 q32 _ q37 q19 _
                   (Tropic.spot_intro q9 q32 2 q19 853 rfl rfl) _ _ q106 q105 q26 (Tropic.Mag.twoMark q9 (Scale.v G))) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ q106 _ _ (Tropic.spot_intro q9 q32 1 q23 853 rfl rfl) q107
                   (Tropic.Step.cmp_link _ q37 _ _ q105 q26) _ q109 q110 :); (Tropic.Mag.finish _ _ q111 :)
                 exact Classical.byContradiction q112)

def δ := a.signal / a.N

theorem δ_pos : 0 < a.δ := by unfold δ; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := a.signal
                                         let q3 := q2 / N a
                                         have q4 := @Scale.instIsStrictOrderedRingR G
                                         let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                         let q6 := Tropic.Step.zero q5
                                         have q10 := fun (q8 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q6 q2) (@signal_pos G kx C p V a) (Tropic.Step.of_zero q5 q2 true q8)
                                         let q12 := Tropic.Op.inv q5 (N a)
                                         have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (N a) (Tropic.Step.one q5)) (Iff.refl (¬Grow 2 (N a) 1)) (And.left (@size G kx C V p a))
                                         have q15 := Tropic.Step.inv_good q5 (N a) q12 rfl false false
                                         have q16 := fun (q11 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_z _ _ _ _ q14 (Iff.mp q15 q11)
                                         have q19 := fun (q17 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q6 q2) (@signal_pos G kx C p V a) (Tropic.Step.sign_cover _ _ q17)
                                         have q22 := fun (q20 : ¬Tropic.Good q5 true false q12) => @Iff.mp (0 < N a) (¬Tropic.Good q5 true true (N a)) (Tropic.Op.ltNot q5 q6 (N a)) (And.right (@size G kx C V p a)) (@Iff.mp _ _
                                           (@Tropic.Step.inv_good q5 _ q12 rfl _ _) (@Tropic.Step.sign_cover q5 q12 q20))
                                         have q23 := Tropic.Step.prod_sign q5 q2 q12 q3 (Tropic.Op.divRow q5 q2 (N a)) false false (Classical.byContradiction q19) (Classical.byContradiction q22)
                                         have q25 := fun (q7 : Tropic.Good q5 true true q3) => Tropic.Step.prod_nz q5 q2 q12 q3 (Tropic.Op.divRow q5 q2 (N a)) q10 q16 (Tropic.Step.sign_zero _ _ q23 q7)
                                         have q26 := @Iff.mpr (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q6 q3) q25
                                         exact Classical.byContradiction (fun (q1 : ¬0 < q3) => q1 q26))

theorem sends_all (s : Scene p) (i) :
    (a.edge s i).image (a.store s) ≤ a.store (s.push i 1) := by
  by_cases h : s.Pending i
  · exact a.sends s i h
  · rw [s.push_fixed i _ h,a.fixed _ _ h,Hom.self_image]

theorem short_all (s : Scene p) (i) :
    (a.store (s.push i 1)).dim - ((a.edge s i).image (a.store s)).dim ≤ a.signal / a.N ^ 200 := by
  by_cases h : s.Pending i
  · exact a.short s i h
  · rw [s.push_fixed i _ h,a.fixed _ _ h,Hom.self_image,sub_self]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := a.signal
     let q3 := q2 / N a ^ 200
     have q4 := @Scale.instIsStrictOrderedRingR G
     let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
     have q8 := fun (q6 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@signal_pos G kx C p V a) (Tropic.Step.sign_cover _ _ q6)
     have q9 := Tropic.Step.prod_sign q5 q2 (Tropic.Op.inv q5 (N a ^ 200)) q3 (Tropic.Op.divRow q5 q2 (N a ^ 200)) false false (Classical.byContradiction q8) (@Iff.mpr _ _ (@Tropic.Step.inv_good q5 _ _ rfl _ _)
       (@Tropic.Step.pow_even q5 _ _ 100 rfl))
     exact Classical.byContradiction (fun (q1 : ¬0 ≤ q3) => q1 q9))

theorem square_all (s : Scene p) (i j) (ne : i ≠ j) :
    (a.edge (s.push i 1) j).comp (a.edge s i) = (a.edge (s.push j 1) i).comp (a.edge s j) := by
  by_cases hi : s.Pending i
  · by_cases hj : s.Pending j
    · exact a.square _ _ _ ne hi hj
    rw [a.fixed _ _ (mt (s.push_pending _ _ _ (Ne.symm ne)).mp hj),a.fixed _ _ hj,
      s.push_fixed j _ hj,Hom.id_comp,Hom.comp_id]
  · rw [a.fixed _ _ (mt (s.push_pending _ _ _ ne).mp hi),a.fixed _ _ hi,
      s.push_fixed i _ hi,Hom.id_comp,Hom.comp_id]

/-- Whole completion. -/
def ride (s : Scene p) (i : Color) : V ⟶ₕ V :=
  Hom.advance (width p i) (a.mod_width i) (fun k => a.edge (s.push i k) i)
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (a.legal_edge J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2) (fun ρ =>
          Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color
          (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) (legal_auto i J)) (width p i)

set_option maxRecDepth 100000 in
theorem legal_ride : Legal a.ride := by unfold ride; (set_option backward.isDefEq.respectTransparency false in
                                                               let q6 := internalSpace Dyn
                                                               let q7 := fun (ρ : PUnit.{1}) => Stage
                                                               let q8 := fun (ρ : Sigma q7) => Board ρ.2
                                                               let q9 := Transfer.Prog.push PUnit.{1} q7 (NSA.fixed Stage) Transfer.Prog.empty p
                                                               let q10 := Transfer.Prog.readType (Sigma q7) q8 q9
                                                               have q31 := NSA.instAllLegalEl (NSA.fixed (Option (Sigma q7)))
                                                               have q62 := NSA.instAllLegalEl (NSA.fixed (Option ((_ : Sigma q8) × Hue)))
                                                               have q74 := @mod_width G kx C V p a
                                                               have q90 := fun (q75 : Scene p) (q76 : NSA.Obj.El Color) (q77 : Probe) => have q88 := (fun (q78 : Probe) (q79 : NSA.Obj.El (Arr q78.obj q77.obj))
                                                                 (q80 : NSA.Obj.El q78.obj → NSA.Obj.El (NSA.fixed ℕ)) (q81 : Plot q80) => have q83 := (fun (q82 : NSA.Obj.El q78.obj) => @Scene.push._proof_1 p q75 q76 (q80 q82) :);
                                                                 have q84 := (@legal_auto _ _ _ q62 (Transfer.Prog.push (Sigma q8) (fun ρ => Hue) Color (Transfer.Prog.push (Sigma q7) q8 q10 q9 q75) q76) q78 :);
                                                                 have q85 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q84 q81) :); have q86 := (@Plot.app _ _ _ _ _ _ _ _
                                                                 (@legal_edge G kx C p V a q78) (fun i => Scene.push q75 q76 (q80 i)) q85 :); have q87 := (@legal_auto _ _ _ (NSA.instAllLegalEl Color) q76 q78 :); (Plot.app q86 q87 :) :);
                                                                 (@plot_fun q77 (fun i => NSA.Obj.El (NSA.fixed ℕ)) (fun i x => Hom V V) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn (NSA.fixed ℕ)) (fun i x => Hom.instLawZoneSpace)
                                                                    (fun i k => a.edge (Scene.push q75 q76 k) q76) q88 :)
                                                               exact fun (q1 : Probe) => have q92 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Scene p) (q5 : Plot q4) => have q73 := (fun (q11 : Probe)
                                                                 (q12 : NSA.Obj.El (Arr q11.obj q2.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El Color) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q11 :);
                                                                 have q30 := (fun (q16 : NSA.Obj.El q11.obj) => have q29 := (fun (q17 : ShelfModel.Stage) => have q27 := (fun (q18 : ShelfModel.Sample → Stage) (q19 : Rep q17 p q18) =>
                                                                 have q22 := (Transfer.Prog.models_push _ q7 (NSA.fixed Stage) _ p _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q25 := (fun (q20 : ShelfModel.Sample → Hue)
                                                                 (q21 : Rep q17 (q13 q16) q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ (q13 q16) _ q20 q22 q21 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℕ)
                                                                 (fun ρ => Stage.full ρ.1.2 ρ.2) _ (NSA.fixed ℕ) _ q23 (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q17 Type Hue) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stage) q27 :) :); (Transfer.doneClose _ _ q29 :) :);
                                                                 have q32 := (Transfer.Prog.plot_push _ (fun ρ => Hue) (@legal_auto _ _ _ q31 q9 q11) q14 :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                 (@Hom.legal_advance G kx C q11) q15) (fun i => width p (q13 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q32) :); have q35 := (fun (q34 : NSA.Obj.El q11.obj) =>
                                                                 @mod_width G kx C V p a (q13 q34) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q33 q35 (plot_proof q35) :); have q51 := (fun (q37 : Probe) (q38 : NSA.Obj.El
                                                                 (Arr q37.obj q11.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El (NSA.fixed ℕ)) (q40 : Plot q39) => have q43 := (fun (q41 : NSA.Obj.El q37.obj) => @Scene.push._proof_1 p (q4
                                                                 (ieval q12 (ieval q38 q41))) (q13 (ieval q38 q41)) (q39 q41) :); have q44 := (Plot.app (@legal_ieval_const q37.obj q11.obj q38 q37) (plot_id q37) :); have q45 := (Plot.app
                                                                 (@legal_ieval_const q11.obj q2.obj q12 q37) q44 :); have q46 := (Transfer.Prog.plot_push _ q8 (@legal_auto _ _ _ q31 q9 q37) (Plot.app (Plot.asLegal q5 q37) q45) :);
                                                                 have q47 := (Transfer.Prog.plot_push _ (fun ρ => Hue) q46 (Plot.app (Plot.asLegal q14 q37) q44) :); have q48 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q43
                                                                 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q47 q40) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_edge G kx C p V a q37) (fun i => Scene.push (q4 (ieval q12 (ieval q38 i)))
                                                                 (q13 (ieval q38 i)) (q39 i)) q48 :); (Plot.app q49 (Plot.app (Plot.asLegal q14 q37) q44) :) :); have q52 := (@plot_fun q11 (fun i => NSA.Obj.El (NSA.fixed ℕ)) (fun i x =>
                                                                 Hom V V) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn (NSA.fixed ℕ)) (fun i x => Hom.instLawZoneSpace) (fun i k => a.edge (Scene.push (q4 (ieval q12 i)) (q13 i) k)
                                                                 (q13 i)) q51 :); have q70 := (fun (q53 : NSA.Obj.El q11.obj) => fun (q54 : Probe) => have q67 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q54.obj))
                                                                 (q57 : NSA.Obj.El q55.obj → NSA.Obj.El (NSA.fixed ℕ)) (q58 : Plot q57) => have q61 := (fun (q59 : NSA.Obj.El q55.obj) => @Scene.push._proof_1 p (q4 (ieval q12 q53)) (q13 q53)
                                                                 (q57 q59) :); have q63 := (@legal_auto _ _ _ q62 (Transfer.Prog.push (Sigma q8) (fun ρ => Hue) Color (Transfer.Prog.push (Sigma q7) q8 q10 q9 (q4 (ieval q12 q53)))
                                                                 (q13 q53)) q55 :); have q64 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q63 q58) :); have q65 := (@Plot.app _ _ _ _ _ _ _ _
                                                                 (@legal_edge G kx C p V a q55) (fun i => Scene.push (q4 (ieval q12 q53)) (q13 q53) (q57 i)) q64 :); have q66 := (@legal_auto _ _ _ (NSA.instAllLegalEl Color) (q13 q53) q55 :);
                                                                 (Plot.app q65 q66 :) :); (@plot_fun q54 (fun i => NSA.Obj.El (NSA.fixed ℕ)) (fun i x => Hom V V) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn (NSA.fixed ℕ)) (fun i x =>
                                                                 Hom.instLawZoneSpace) (fun i k => a.edge (Scene.push (q4 (ieval q12 q53)) (q13 q53) k) (q13 q53)) q67 :) :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q36 q52) q70
                                                                 (@plot_proof q11 _ q70) :); (@Plot.app _ _ _ _ _ _ _ _ q71 (fun i => width p (q13 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q32) :) :); (@plot_fun q2 (fun i =>
                                                                 NSA.Obj.El Color) (fun i x => Hom V V) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn Color) (fun i x => Hom.instLawZoneSpace) (fun i i_1 => Hom.advance (width p i_1)
                                                                 (q74 i_1) (fun k => a.edge (Scene.push (q4 i) i_1 k) i_1) (q90 (q4 i) i_1) (width p i_1)) q73 :) :);
                                                                 (@plot_fun q1 (fun i => Scene p) (fun i x => NSA.Obj.El Color → Hom V V) q6 (Space.hom q6 C.zoneSpace) (fun i => instLawElInternalSpaceDyn q10) (fun i x => instLawForallHom)
                                                                    (fun i s i_1 => Hom.advance (width p i_1) (q74 i_1) (fun k => a.edge (Scene.push s i_1 k) i_1) (q90 s i_1) (width p i_1)) q92 :))

theorem ride_in (s i) : (a.ride s i).image (a.store s) ≤ a.store (s.fill i) := by
  have h := Hom.advance_in (hU := by exact fun I => plot_fun fun J r x a_1 => Plot.app (a.legal_store J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2) (fun ρ =>
    Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color
    (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) _ (a.mod_width i) (fun k => a.edge (s.push i k) i)
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (a.legal_edge J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2) (fun ρ =>
          Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color
          (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) (legal_auto i J)) (fun k => a.store (s.push i k)) (fun k _ => by
      simpa only [Scene.push_add] using a.sends_all (s.push i k) i) le_rfl
  rw [s.push_zero] at h; exact h

theorem ride_short (s i) :
    (a.store (s.fill i)).dim - ((a.ride s i).image (a.store s)).dim ≤ a.δ := by
  have h := Hom.advance_short (hU := by exact fun I => plot_fun fun J r x a_1 => Plot.app (a.legal_store J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2) (fun ρ =>
    Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color
    (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) _ (a.mod_width i) (fun k => a.edge (s.push i k) i)
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (a.legal_edge J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2) (fun ρ =>
          Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color
          (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) (legal_auto i J)) (fun k => a.store (s.push i k)) (fun k _ => by
      simpa only [Scene.push_add] using a.sends_all (s.push i k) i)
    (a.signal / a.N ^ 200)
    (fun k _ => by simpa only [Scene.push_add] using a.short_all (s.push i k) i)
  rw [s.push_zero] at h
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_right (a.size_width i)
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := a.signal
         let q3 := q2 / N a ^ 200
         have q4 := @Scale.instIsStrictOrderedRingR G
         let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
         have q8 := fun (q6 : ¬Tropic.Good q5 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@signal_pos G kx C p V a) (Tropic.Step.sign_cover _ _ q6)
         have q9 := Tropic.Step.prod_sign q5 q2 (Tropic.Op.inv q5 (N a ^ 200)) q3 (Tropic.Op.divRow q5 q2 (N a ^ 200)) false false (Classical.byContradiction q8) (@Iff.mpr _ _ (@Tropic.Step.inv_good q5 _ _ rfl _ _)
           (@Tropic.Step.pow_even q5 _ _ 100 rfl))
         exact Classical.byContradiction (fun (q1 : ¬0 ≤ q3) => q1 q9)))).trans ?_
  unfold δ; (set_option backward.isDefEq.respectTransparency false in
             let q2 := N a ^ 141
             let q3 := a.signal
             let q4 := N a ^ 200
             let q5 := q3 / q4
             let q6 := q2 * q5
             let q7 := q3 / N a
             have q9 := @Scale.instIsStrictOrderedRingR G
             let q10 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q9 }
             let q11 := Tropic.Step.one q10
             have q13 := fun (q8 : Tropic.Good q10 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
             let q14 := Tropic.Op.inv q10 q4
             let q15 := Tropic.Op.inv q10 (N a)
             let q16 := Tropic.Op.sub q10 q6 q7
             let q17 : (Tropic.Basis q10) := { base := 533, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q11) fun h => N a) (Tropic.fork q10 2 (fun h => q2) (Tropic.fork q10 3 (fun h => q4) fun h => q14)))
                                                 (Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q3) (Tropic.fork q10 6 (fun h => q5) fun h => q6)) (Tropic.fork q10 8 (fun h => q15) (Tropic.fork q10 9 (fun h => q7) fun h => q16))) }
             have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q17 0 q11 533 rfl rfl)
             let q19 := Tropic.Step.two q10
             have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q18) 58
             have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q22 := @Iff.mp _ (¬Tropic.Cmp q10 q19 (N a) q11) (Iff.refl (¬Grow 2 (N a) 1)) (And.left (@size G kx C V p a))
             have q23 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q17 1 (N a) 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 2 q2 533 rfl rfl) _ (@Eq.refl (Scale.R G) q2) (Tropic.Step.cmp_z _ _ _ _ q22)
             have q24 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.ofUnit _ _ q19 _ q23)
             have q25 := Tropic.Mag.ofUnit _ _ q19 _ (@Tropic.Mag.negUnit q10 q17 _ (@Tropic.Mag.ofPow q10 q17 _ _ (Tropic.spot_intro q10 q17 1 (N a) 533 rfl rfl) q4 _ (@Tropic.spot_intro q10 q17 3 q4 533 rfl rfl) 200 rfl
               (Tropic.Step.cmp_z _ _ _ _ q22)))
             have q28 := fun (q26 : Tropic.Good q10 false false q4) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q10 _ q4 199 rfl) q26)
             have q29 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q17 3 q4 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 4 q14 533 rfl rfl) (@Eq.refl (Scale.R G) q14) q28
             have q30 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q29)
             let q32 := Tropic.Step.zero q10
             have q34 := fun (q31 : Tropic.Good q10 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q10 true true q3) (Tropic.Op.ltNot q10 q32 q3) (@signal_pos G kx C p V a) (Tropic.Step.of_zero q10 q3 true q31)
             have q37 := fun (q35 : Tropic.Good q10 false false q14) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q10 _ q4 199 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q4 q14 (@Eq.refl
               (Scale.R G) q14) _ _) q35))
             have q38 := Tropic.Step.prod_nz q10 q3 q14 q5 (Tropic.Op.divRow q10 q3 q4) q34 q37
             have q39 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q17 5 q3 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 4 q14 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 6 q5 533 rfl rfl) (Tropic.Op.divRow q10 q3 q4) q38
             have q40 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.ofUnit _ _ q19 _ q39)
             have q41 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q25 _ q40)
             have q44 := fun (q42 : Tropic.Good q10 false false q2) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q10 _ q2 140 (@Eq.refl (Scale.R G) q2)) q42)
             have q45 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q17 2 q2 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 6 q5 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 7 q6 533 rfl rfl) rfl
               (Tropic.Step.prod_nz q10 q2 q5 q6 rfl q44 q38)
             have q46 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q17 1 (N a) 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 8 q15 533 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q22)
             have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q45) _ (Tropic.Mag.ofUnit _ _ q19 _ q46)
             have q50 := fun (q48 : Tropic.Good q10 false false q15) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 _ q15 rfl _ _) q48)
             have q51 := Tropic.Step.prod_nz q10 q3 q15 q7 (Tropic.Op.divRow q10 q3 (N a)) q34 q50
             have q52 := Tropic.Mag.ofMul q10 q17 q3 (Tropic.Pack.spot (Nat.pow 533 5)) (Tropic.spot_intro q10 q17 5 q3 533 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 533 8)) (Tropic.spot_intro q10 q17 8 q15 533 rfl rfl) q7 (Tropic.Pack.spot
               (Nat.pow 533 9)) (Tropic.spot_intro q10 q17 9 q7 533 rfl rfl) (Tropic.Op.divRow q10 q3 (N a)) q51
             have q53 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q52)
             have q55 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q16 _ (@Tropic.spot_intro q10 q17 10 q16 533 rfl rfl) q7 _ (Tropic.spot_intro q10 q17 9 q7 533 rfl rfl) q6 _
               (Tropic.spot_intro q10 q17 7 q6 533 rfl rfl) (@Tropic.Op.subRow q10 q6 q7)))
             have q65 := fun (q63 : ¬Tropic.Good q10 true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q10 true true q3) (Tropic.Op.ltNot q10 q32 q3) (@signal_pos G kx C p V a) (Tropic.Step.sign_cover _ _ q63)
             have q66 := Tropic.Step.inv_good q10 (N a) q15 rfl true false
             have q69 := fun (q67 : ¬Tropic.Good q10 true false q2) => @Iff.mp (0 < N a) (¬Tropic.Good q10 true true (N a)) (Tropic.Op.ltNot q10 q32 (N a)) (And.right (@size G kx C V p a)) (@Iff.mp _ _ (@Tropic.Step.pow_odd q10 _ q2 70
               (@Eq.refl (Scale.R G) q2) _) (@Tropic.Step.sign_cover q10 q2 q67))
             have q70 := Iff.mp (Tropic.Step.pow_odd q10 (N a) q2 70 rfl false) (Classical.byContradiction q69)
             have q71 := Tropic.Step.prod_sign q10 q3 q15 q7 (Tropic.Op.divRow q10 q3 (N a)) false false (Classical.byContradiction q65) (Iff.mpr q66 q70)
             have q73 := fun (q62 : Tropic.Good q10 true true q7) => Tropic.Step.prod_nz q10 q3 q15 q7 (Tropic.Op.divRow q10 q3 (N a)) q34 q50 (Tropic.Step.sign_zero _ _ q71 q62)
             have q79 := Tropic.checked q10 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 533 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 533 0)) 58) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 533 1)) 141) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 2))))) (Tropic.Pack.plus
               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 533 1)) 200) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
               (Nat.pow 533 3)) (Tropic.Pack.spot (Nat.pow 533 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 533 5)) (Tropic.Pack.spot (Nat.pow 533 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 6)))))))
               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 533 2)) (Tropic.Pack.spot (Nat.pow 533 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 7)))) (Tropic.Pack.plus
               (Tropic.Pack.spot (Nat.pow 533 1)) (Tropic.Pack.spot (Nat.pow 533 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 533 5)) (Tropic.Pack.spot (Nat.pow 533 8)))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 9))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 533 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 0)))) 57) (Tropic.Pack.plus
               (Tropic.Pack.spot (Nat.pow 533 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 9))))))))) 533 rfl rfl
             have q81 := fun (q1 : ¬q6 ≤ q7) => have q59 := (fun (q57 : ¬Tropic.Good q10 true false q16) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q6 q7) (@Tropic.Step.sign_cover q10 q16 q57)) :);
               have q60 := (Tropic.Lin.ofGood q10 q17 true q7 false q16 (Tropic.Pack.spot (Nat.pow 533 10)) (Tropic.spot_intro q10 q17 10 q16 533 rfl rfl) (Classical.byContradiction q59) :); have q75 := (fun
               (q54 : ¬Tropic.Cmp q10 q19 q7 q6) => have q56 := (Tropic.Lin.ofSmall q10 q17 true q7 true q6 (Tropic.Pack.spot (Nat.pow 533 7)) (Tropic.spot_intro q10 q17 7 q6 533 rfl rfl) q54 :); have q61 := (Tropic.Lin.plus q10 q17 true q7
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 7))) q56 (Tropic.Pack.spot (Nat.pow 533 10)) q60 :); (Tropic.Lin.finish q10 q17 true q7 true (Tropic.Pack.spot (Nat.pow 533 9)) (Tropic.spot_intro q10 q17 9 q7 533 rfl rfl)
               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 533 10)) (Tropic.Pack.spot (Nat.pow 533 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 7))))) (Tropic.Pack.plus
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 533 7))) (Tropic.Pack.spot (Nat.pow 533 10)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q61) 0 (@Tropic.checked q10 q17 _ 533 rfl rfl) q73 :) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _
               (Tropic.spot_intro q10 q17 9 q7 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 7 q6 533 rfl rfl) (Classical.byContradiction q75) q51 (Tropic.Mag.rootMark q10 q19) :); have q77 := (Tropic.Mag.plus _ _ _ _
               (@Tropic.Mag.times q10 q17 q19 _ (@Tropic.Mag.strong q10 q17 q19 q19 q11 _ (Tropic.spot_intro q10 q17 0 q11 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 1 (N a) 533 rfl rfl) q22 q13) 57) _ q76 :);
               have q78 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q53 _ q77) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q17 0 q11 533 rfl rfl) _ _ (Tropic.spot_intro q10 q17 1
               (N a) 533 rfl rfl) q22 q13 _ (Tropic.Mag.plus _ _ _ _ q41 _ q78) q79 :); (Tropic.Mag.finish _ _ q80 :)
             exact Classical.byContradiction q81)

theorem ride_natural (s t : Scene p) (i)
    (f : ℕˢ → (V ⟶ₕ V))
    (h : ∀ k < width p i, (f (k+1)).comp (a.edge (s.push i k) i) =
      (a.edge (t.push i k) i).comp (f k))
    (hf : Legal f) :
    (f (width p i)).comp (a.ride s i) = (a.ride t i).comp (f 0) :=
  Hom.advance_square (ha := by exact fun I => hf I) _ _ _ _ _ _ _ h

theorem ride_edge (s i j) (ne : i ≠ j) :
    (a.edge (s.fill i) j).comp (a.ride s i) =
      (a.ride (s.push j 1) i).comp (a.edge s j) := by
  have h := a.ride_natural (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (a.legal_edge J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2)
                                       (fun ρ => Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push
                                       ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                       Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                       (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) (legal_auto j J)) s (s.push j 1) i (fun k => a.edge (s.push i k) j) (fun k _ => by
    rw [← Scene.push_add,a.square_all _ _ _ ne,s.push_comm])
  rw [s.push_zero] at h; exact h

theorem ride_comm (s i j) (ne : i ≠ j) :
    (a.ride (s.fill i) j).comp (a.ride s i) =
      (a.ride (s.fill j) i).comp (a.ride s j) := by
  have h := a.ride_natural (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_ride a J) (Transfer.Prog.plot_read ((_ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) × ℕ) (fun ρ => Board ρ.1.1.1.2)
                                       (fun ρ => Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push
                                       ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                       Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                       (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) (legal_auto j J)) s (s.fill j) i (fun k => a.ride (s.push i k) j) (fun k _ => by
    rw [← Scene.push_add, ← a.ride_edge _ _ _ (Ne.symm ne)]
    unfold Scene.fill
    rw [s.push_comm])
  rw [s.push_zero] at h; exact h

/-- Kernel of completion along a color (within state space).
By small cokernel its dimension is approximately the dimension loss. -/
def drop (s : Scene p) (i) := a.store s ⊓ (a.ride s i).ker

theorem legal_drop : Legal a.drop := by unfold drop; exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1)) (Plot.app (a.legal_store J_1) (Plot.app
                                          (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_1) (legal_auto V J_1)) (legal_auto V J_1)) (Plot.app (Plot.app
  (legal_ride a J_1) (Plot.app (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_2))

theorem drop_bill (s i) :
    let loss := (a.store s).dim - (a.store (s.fill i)).dim
    loss ≤ (a.drop s i).dim ∧ (a.drop s i).dim ≤ loss + a.δ := by
  dsimp only
  unfold drop
  have h := (a.ride s i).dim_inf_ker_add_image (a.store s)
  constructor <;>
    linarith only [h,Sub.dim_mono (a.ride_in s i),a.ride_short s i]

theorem drop_bound (s i) : (a.drop s i).dim ≤ a.signal * a.N ^ 3 := by
  calc
    _ ≤ _ := (a.drop_bill s i).2
    _ ≤ 2 * (a.signal * a.N ^ 2) + a.δ := by
      unfold N; linarith only [(abs_le.mp (a.rough s)).2,(abs_le.mp (a.rough (s.fill i))).1]
    _ ≤ _ := by unfold δ; (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q3 := a.signal
                           let q4 := q3 * N a ^ 2
                           let q5 := 2 * q4
                           let q6 := q3 / N a
                           let q7 := q5 + q6
                           let q8 := N a ^ 3
                           let q9 := q3 * q8
                           have q11 := @Scale.instIsStrictOrderedRingR G
                           let q12 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q11 }
                           let q13 := Tropic.Step.one q12
                           have q15 := fun (q10 : Tropic.Good q12 false false q13) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
                           let q16 := Tropic.Op.inv q12 (N a)
                           let q17 := Tropic.Op.sub q12 q7 q9
                           let q18 : (Tropic.Basis q12) := { base := 27, env := Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q13) (Tropic.fork q12 1 (fun h => N a) fun h => q16)) (Tropic.fork q12 3 (fun h => q3)
                                                               (Tropic.fork q12 4 (fun h => q6) fun h => q8))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => q9) (Tropic.fork q12 7 (fun h => q5) fun h => q4)) (Tropic.fork q12 9 (fun h =>
                             q7) (Tropic.fork q12 10 (fun h => q17) fun h => N a ^ 2))) }
                           have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q18 0 q13 27 rfl rfl)
                           let q20 := Tropic.Step.two q12
                           have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q19) 4
                           have q22 := @Iff.mp _ (¬Tropic.Cmp q12 q20 (N a) q13) (Iff.refl (¬Grow 2 (N a) 1)) (And.left (@size G kx C V p a))
                           have q23 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q18 1 (N a) 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 2 q16 27 rfl rfl) (@Eq.refl (Scale.R G) q16) (Tropic.Step.cmp_z _ _ _ _ q22)
                           have q24 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q23)
                           let q26 := Tropic.Step.zero q12
                           have q28 := fun (q25 : Tropic.Good q12 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q12 true true q3) (Tropic.Op.ltNot q12 q26 q3) (@signal_pos G kx C p V a) (Tropic.Step.of_zero q12 q3 true q25)
                           have q31 := fun (q29 : Tropic.Good q12 false false q16) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.inv_good q12 _ q16 (@Eq.refl (Scale.R G) q16) _ _) q29)
                           have q32 := Tropic.Step.prod_nz q12 q3 q16 q6 (Tropic.Op.divRow q12 q3 (N a)) q28 q31
                           have q33 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q18 3 q3 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 2 q16 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 4 q6 27 rfl rfl) (Tropic.Op.divRow q12 q3 (N a)) q32
                           have q34 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.ofUnit _ _ q20 _ q33)
                           have q35 := Tropic.Mag.ofUnit _ _ q20 _ (@Tropic.Mag.negUnit q12 q18 _ (@Tropic.Mag.ofPow q12 q18 _ _ (Tropic.spot_intro q12 q18 1 (N a) 27 rfl rfl) q8 _ (@Tropic.spot_intro q12 q18 5 q8 27 rfl rfl) 3 rfl
                             (Tropic.Step.cmp_z _ _ _ _ q22)))
                           have q38 := fun (q36 : Tropic.Good q12 false false q8) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 _ q8 2 rfl) q36)
                           have q39 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q18 3 q3 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 5 q8 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 6 q9 27 rfl rfl) (@Eq.refl (Scale.R G) q9)
                             (Tropic.Step.prod_nz q12 q3 q8 q9 rfl q28 q38)
                           have q40 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q39)
                           have q42 := Tropic.Op.scaleMul q12 2 q4 q5 1 2 rfl (Tropic.Op.castRow q12 2)
                           have q43 := Tropic.Lin.rscale q12 q18 q5 (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q12 q18 7 q5 27 rfl rfl) q4 (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q12 q18 8 q4 27 rfl rfl) 1 2 q42
                           have q44 := Tropic.Lin.rzNeg q12 q18 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2))) q43
                           have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q18 7 q5 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 9 q7 27 rfl rfl) rfl
                           have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q12 q18 _ (@Tropic.Lin.radd q12 q18 q17 _ (@Tropic.spot_intro q12 q18 10 q17 27 rfl rfl) q9 _ (Tropic.spot_intro q12 q18 6 q9 27 rfl rfl) q7 _
                             (Tropic.spot_intro q12 q18 9 q7 27 rfl rfl) (@Tropic.Op.subRow q12 q7 q9)))
                           have q47 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
                           have q49 := Tropic.spot_intro q12 q18 11 (N a ^ 2) 27 rfl rfl
                           have q52 := fun (q50 : Tropic.Good q12 false false (N a ^ 2)) => Tropic.Step.cmp_z _ _ _ _ q22 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 _ _ 1 rfl) q50)
                           have q53 := Tropic.Step.prod_nz q12 q3 (N a ^ 2) q4 rfl q28 q52
                           have q54 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q18 3 q3 27 rfl rfl) _ _ q49 _ _ (Tropic.spot_intro q12 q18 8 q4 27 rfl rfl) rfl q53
                           have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q18 q20 _ (@Tropic.Mag.ofPow q12 q18 _ _ (Tropic.spot_intro q12 q18 1 (N a) 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q18 11 _ 27 rfl rfl) 2 rfl
                             (Tropic.Step.cmp_z _ _ _ _ q22))) _ (Tropic.Mag.ofUnit _ _ q20 _ q54)
                           have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q19) _ q55
                           have q59 := fun (q48 : Tropic.Cmp q12 q20 q9 q4) => have q57 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.plus q12 q18 q20 _ q40 _ (@Tropic.Mag.weak q12 q18 q20 q20 q9 _
                             (Tropic.spot_intro q12 q18 6 q9 27 rfl rfl) q4 _ (Tropic.spot_intro q12 q18 8 q4 27 rfl rfl) q48 (Tropic.Step.prod_nz q12 q3 q8 q9 rfl q28 q38) (@Tropic.Mag.rootMark q12 q20))) :);
                             have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q18 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 1 (N a) 27 rfl rfl) q22 q15 _ (Tropic.Mag.plus _ _ _ _ q56 _ q57)
                             (@Tropic.checked q12 q18 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
                           have q60 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q18 8 q4 27 rfl rfl) q59
                           have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q60 2
                           have q72 := fun (q70 : ¬Tropic.Good q12 true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q12 true true q3) (Tropic.Op.ltNot q12 q26 q3) (@signal_pos G kx C p V a) (Tropic.Step.sign_cover _ _ q70)
                           have q73 := Tropic.Step.inv_good q12 (N a) q16 rfl true false
                           have q76 := fun (q74 : ¬Tropic.Good q12 true false q16) => @Iff.mp (0 < N a) (¬Tropic.Good q12 true true (N a)) (Tropic.Op.ltNot q12 q26 (N a)) (And.right (@size G kx C V p a)) (@Iff.mp _ _
                             (@Tropic.Step.inv_good q12 _ q16 (@Eq.refl (Scale.R G) q16) _ _) (@Tropic.Step.sign_cover q12 q16 q74))
                           have q77 := Iff.mpr (Tropic.Step.pow_odd q12 (N a) q8 1 rfl false) (Iff.mp q73 (Classical.byContradiction q76))
                           have q78 := Tropic.Step.prod_sign q12 q3 q8 q9 rfl false false (Classical.byContradiction q72) q77
                           have q80 := fun (q69 : Tropic.Good q12 true true q9) => Tropic.Step.prod_nz q12 q3 q8 q9 rfl q28 q38 (Tropic.Step.sign_zero _ _ q78 q69)
                           have q87 := Tropic.checked q12 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                             (Tropic.Pack.spot (Nat.pow 27 0)) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                             (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 27 0)))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))))) 27 rfl rfl
                           have q89 := fun (q1 : ¬q7 ≤ q9) => have q65 := (fun (q63 : ¬Tropic.Good q12 true false q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q7 q9) (@Tropic.Step.sign_cover q12 q17 q63)) :);
                             have q66 := (Tropic.Lin.ofGood q12 q18 true q9 false q17 (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q12 q18 10 q17 27 rfl rfl) (Classical.byContradiction q65) :); have q82 := (fun
                             (q41 : ¬Tropic.Cmp q12 q20 q9 q6) => have q62 := (Tropic.Lin.ofSmall q12 q18 true q9 true q6 (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q12 q18 4 q6 27 rfl rfl) q41 :);
                             have q67 := (Tropic.Lin.plus q12 q18 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q62 (Tropic.Pack.spot (Nat.pow 27 10)) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.plus _ _ _ _ _ q47 _ q61) _ q67 :); (Tropic.Lin.finish q12 q18 true q9 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q12 q18 6 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2)))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 27 8))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.spot (Nat.pow 27 10)))) q68 0 (@Tropic.checked q12 q18 _ 27 rfl rfl) q80 :) :);
                             have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q18 6 q9 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 4 q6 27 rfl rfl) (Classical.byContradiction q82) (Tropic.Step.prod_nz q12 q3 q8 q9 rfl q28 q38)
                             (Tropic.Mag.rootMark q12 q20) :); have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q18 q20 _ (@Tropic.Mag.strong q12 q18 q20 q20 q13 _ (Tropic.spot_intro q12 q18 0 q13 27 rfl rfl) _ _
                             (Tropic.spot_intro q12 q18 1 (N a) 27 rfl rfl) q22 q15) 3) _ q83 :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q40) _ q84 :); have q86 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ q21 _ q34) _ q85 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q18 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q12 q18 1 (N a) 27 rfl rfl) q22 q15 _ q86 q87 :);
                             (Tropic.Mag.finish _ _ q88 :)
                           exact Classical.byContradiction q89)

theorem drop_in (s t : Scene p) (i) (f g : V ⟶ₕ V)
    (in_store : f.image (a.store s) ≤ a.store t)
    (comm : g.comp (a.ride s i) = (a.ride t i).comp f) :
    f.image (a.drop s i) ≤ a.drop t i := by
  refine le_inf ((f.image_mono (show a.drop s i ≤ a.store s from inf_le_left)).trans in_store) ?_
  rw [Hom.image_le,Hom.ker,← Hom.preimage_comp,← comm,Hom.preimage_comp]
  exact (show a.drop s i ≤ (a.ride s i).ker from inf_le_right).trans
    (Hom.ker_le_preimage ..)

theorem edge_drop (s i j) (ne : i ≠ j) :
    (a.edge s i).image (a.drop s j) ≤ a.drop (s.push i 1) j :=
  a.drop_in _ _ _ _ _ (a.sends_all s i) (a.ride_edge s j i (Ne.symm ne))

theorem ride_drop (s i j) (ne : i ≠ j) :
    (a.ride s i).image (a.drop s j) ≤ a.drop (s.fill i) j :=
  a.drop_in _ _ _ _ _ (a.ride_in s i) (a.ride_comm s j i (Ne.symm ne))

end Cube
end OAI.NumberTheory.EllipticRank.FW
