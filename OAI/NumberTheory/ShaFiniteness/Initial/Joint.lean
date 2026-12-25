-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Square

/-!
# Joint injectivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


namespace Cutting

theorem joint (u : Cutting) {n : ℕ} (s : Fin n → Stamp)
    (h : Pairwise (fun i j => (s i).Apart (s j)))
    {w : ℝ} (hw : w = ∑ i, (s i).width)
    (x) (k : ∀ i, (u.band w).ev (s i) x = 0) : x = 0 := by
  let f (i : fixed (Fin n)) : Slot := Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) (fixed (Fin n)) Transfer.Prog.empty i) (fixed Stamp) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Fin n) (q3 : Rep q1 i q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Fin n) (fixed (Fin n)) _ i _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => s ρ.2) _ (fixed Stamp) _ q4 (@Transfer.tr_std q1 Type Stamp) :);
                                             (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Fin n)) q6 :)
                                           exact Transfer.doneClose _ _ q8))
  have fi (i) : f (std i) = lip (s i) := by unfold f; (suffices q0 : s i = s i from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Fin n) (q3 : Rep q1 (std i) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Fin n) (fixed
                                                            (Fin n)) _ (std i) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => s ρ.2) _ (fixed Stamp) _ q4
                                                            (@Transfer.tr_std q1 Type Stamp) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Fin n)) q6 :)
                                                          have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                          have q10 := @Transfer.tr_std ShelfModel.Stage.first (Fin n) i
                                                          have q11 := Transfer.Prog.models_push _ (fun ρ => Fin n) (fixed (Fin n)) _ (std i) _ (fun i_1 => i) q9 q10
                                                          have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q11
                                                          have q13 := @Transfer.tr_std ShelfModel.Stage.first Stamp (s i)
                                                          exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q12 q13) (fun (q14 : ShelfModel.Sample) => q0))); rfl
  have surj (i : fixed (Fin n)) : ∃ a, i = std a :=
    Setup.standard_of_mem Set.finite_univ (by (suffices q0 : ∀ (i : Fin n), i ∈ Set.univ from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Fin n) (q3 : Rep q1 i q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Fin n) (fixed
                                                    (Fin n)) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ Set.univ) _ _ q5 :); have q7 := (Transfer.finish _ _ q6 (fun
                                                    (q4 : ShelfModel.Sample) => q0 (q2 q4)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Fin n)) q8 :)
                                                  exact Transfer.doneClose _ _ q10); clear i; intro i); trivial)
  have live (i) : u.z.Live (f i) := by
    obtain ⟨i,rfl⟩ := surj i; rw [fi]; exact u.lip_live _
  have ap : ∀ i j, i ≠ j → (f i).Apart (f j) := by
    unfold f; (suffices q0 : ∀ (i j : Fin n), ¬i = j → (s i).b ≤ (s j).a ∨ (s j).b ≤ (s i).a from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q1 := @Transfer.tr_std ShelfModel.Stage.first Type (Fin n)
                  let q3 := fixed (Fin n)
                  have q53 : (∀ (q2 : NSA.Obj.El q3) (q4 : Reidx ShelfModel.Stage.first) (q5 : ShelfModel.Sample → Fin n), Rep q4.stage q2 q5 → Transfer.Tr q4.stage (∀ (x : NSA.Obj.El q3), q2 ≠ x → Slot.Apart (Transfer.Prog.read
                    ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty q2) (fixed Stamp) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 q2)
                    (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty q2) (fixed Stamp)) fun j =>
                    Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty q2)
                    (fixed Stamp)) q3 q2 (Fin n) (Transfer.tr_std Type (Fin n)) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Fin n) q3 Transfer.Prog.empty q2) (fixed Stamp)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty q2) (fixed Stamp)
                    (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty q2 (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp)))) (Transfer.Prog.read
                    ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.snd) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty x) (fixed Stamp) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 x)
                    (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.snd) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty x) (fixed Stamp)) fun j_1 =>
                    Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.snd) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty x)
                    (fixed Stamp)) q3 x (Fin n) (Transfer.tr_std Type (Fin n)) fun y h => Transfer.doneBase j_1 (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.snd) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Fin n) q3 Transfer.Prog.empty x) (fixed Stamp)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.snd) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty x) (fixed Stamp)
                    (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty x (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp))))) fun i =>
                    ∀ (y : Fin n), ¬q5 i = y → (s (q5 i)).b ≤ (s y).a ∨ (s y).b ≤ (s (q5 i)).a) := fun (q2 : NSA.Obj.El q3) (q4 : Reidx ShelfModel.Stage.first) (q5 : ShelfModel.Sample → Fin n) (q6 : Rep q4.stage q2 q5) => have q19 := (fun
                    (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → Fin n) (q14 : Rep q12 q2 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin n) q3 _ q2 _ q13 (@Transfer.Prog.models_empty q12) q14 :);
                    have q16 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => s ρ.2) _ (fixed Stamp) _ q15 (@Transfer.tr_std q12 Type Stamp) :); (Transfer.doneBase q12 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
                    (@Transfer.tr_std q12 Type (Fin n)) q17 :) :); have q20 := (Transfer.doneClose _ _ q19 :); let q21 := (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty q2) (fixed Stamp) q20 :); let q22 := (Slot.I q21 :);
                    have q51 : (∀ (q7 : NSA.Obj.El q3) (q8 : Reidx q4.stage) (q9 : ShelfModel.Sample → Fin n), Rep q8.stage (α := fun (i : ShelfModel.Sample) => Fin n) q7 q9 → Transfer.Tr q8.stage (¬q2 = q7 → Slot.Apart q21
                      (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                      Fin n) q3 Transfer.Prog.empty q7) (fixed Stamp) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 q7) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun
                      (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q7) (fixed Stamp)) fun (j : ShelfModel.Stage) =>
                      Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun
                      (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q7) (fixed Stamp)) q3 q7 (Fin n) (Transfer.tr_std Type (Fin n)) fun (y : ShelfModel.Sample → Fin n) (h : Rep j (α := fun (i : ShelfModel.Sample) => Fin n) q7 y) =>
                      Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                      Fin n) q3 Transfer.Prog.empty q7) (fixed Stamp)) (Transfer.Prog.fits (j := j) ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2)
                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q7) (fixed Stamp) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Fin n) PUnit.unit (y i))
                      (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q7 (fun (i : ShelfModel.Sample) => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp))))) fun
                      (i : ShelfModel.Sample) => ¬q5 (q8.run i) = q9 i → LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                      (ρ : Unit) => ℝ) () (s (q5 (q8.run i))).b) (s (q9 i)).a)) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (s (q5
                      (q8.run i))).b) (s (q9 i)).a) : ℝ) ∨ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) =>
                      ℝ) () (s (q9 i)).b) (s (q5 (q8.run i))).a)) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (s (q9 i)).b) (s (q5
                      (q8.run i))).a) : ℝ)) := (fun (q7 : NSA.Obj.El q3) (q8 : Reidx q4.stage) (q9 : ShelfModel.Sample → Fin n) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _
                    (Rep.reidx q6 q8) q10) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q21 _ (fun i => s (q5 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q20 _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ q3 _ q2 _ _ (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q6 q8))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q21) _ q23 :);
                    have q25 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q22 _ (fun i => (s (q5 (q8.run i))).toBand) (@Transfer.Prog.models_empty q8.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
                    (HB.b._proof_1 q22) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.b q22) _ (fun i => (s (q5 (q8.run i))).b) (@Transfer.Prog.models_empty q8.stage) q26 :); have q35 := (fun
                    (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Fin n) (q30 : Rep q28 q7 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Fin n) q3 _ q7 _ q29 (@Transfer.Prog.models_empty q28) q30 :);
                    have q32 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => s ρ.2) _ (fixed Stamp) _ q31 (@Transfer.tr_std q28 Type Stamp) :); (Transfer.doneBase q28 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
                    (@Transfer.tr_std q28 Type (Fin n)) q33 :) :); have q36 := (Transfer.doneClose _ _ q35 :); let q37 := (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty q7) (fixed Stamp) q36 :); let q38 := (Slot.I q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q37 _ (fun i => s
                    (q9 i)) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q36 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q3 _ q7 _ q9 (@Transfer.Prog.models_empty q8.stage) q10)) :);
                    have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q37) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q38 _ (fun i => (s (q9 i)).toBand)
                    (@Transfer.Prog.models_empty q8.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q38) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.a q38) _ (fun i => (s
                    (q9 i)).a) q27 q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 q38) _ q41 :); have q46 := (Transfer.Prog.models_push _
                    (fun ρ => ℝ) (fixed ℝ) _ (HB.b q38) _ (fun i => (s (q9 i)).b) (@Transfer.Prog.models_empty q8.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q22) _ q25 :);
                    have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.a q22) _ (fun i => (s (q5 (q8.run i))).a) q46 q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); (Transfer.tr_arrow _
                    (Slot.Apart q21 q37) _ _ q11 (Transfer.tr_or _ _ _ _ q44 q49) :) :); (Transfer.tr_all _ _ (fun j => q2 ≠ j → Slot.Apart q21 (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty j) (fixed Stamp) (Transfer.doneClose
                                                                                            (Transfer.charge ShelfModel.Stage.first q3 j) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty j) (fixed Stamp)) fun j_1 => Transfer.dischargeFixed ShelfModel.Stage.first
                                                                                            (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                            Fin n) q3 Transfer.Prog.empty j) (fixed Stamp)) q3 j (Fin n) (Transfer.tr_std Type (Fin n)) fun y h => Transfer.doneBase j_1 (Transfer.Prog.Fits
                                                                                            ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty j) (fixed Stamp))
                                                                                            (Transfer.Prog.fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                            Fin n) q3 Transfer.Prog.empty j) (fixed Stamp) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ =>
                                                                                            Fin n) q3 Transfer.Prog.empty j (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp))))) (fun i j => ¬q5 i = j → (s
                                                                                            (q5 i)).b ≤ (s j).a ∨ (s j).b ≤ (s (q5 i)).a) (@Transfer.tr_std q4.stage Type (Fin n)) q51 :)
                  have q54 := Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El q3), i ≠ j → Slot.Apart (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Fin n) q3 Transfer.Prog.empty i) (fixed Stamp) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 i) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ =>
                    s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) q3 i (Fin n) (Transfer.tr_std Type (Fin n)) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n)
                    (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i (fun i =>
                    PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp)))) (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Fin n) q3 Transfer.Prog.empty j) (fixed Stamp) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 j) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty j) (fixed Stamp)) fun j_1 => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ =>
                    s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty j) (fixed Stamp)) q3 j (Fin n) (Transfer.tr_std Type (Fin n)) fun y h => Transfer.doneBase j_1 (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n)
                    (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty j) (fixed Stamp)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty j) (fixed Stamp) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty j (fun i =>
                    PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp))))) (fun i i_1 => ∀ (j : Fin n), ¬i_1 = j → (s i_1).b ≤ (s j).a ∨ (s j).b ≤ (s i_1).a) q1 q53
                  exact Transfer.finish _ _ q54 (fun (q55 : ShelfModel.Sample) => q0))); exact fun i j hij => h hij
  have sum : hsum (fun i => (f i).mu) = screen w := by
    have pos : 0 ≤ w := hw ▸ Finset.sum_nonneg (fun i _ => (s i).width_pos.le)
    rw [screen,max_eq_left pos,hw]
    unfold f; (suffices q0 : ∀ (capture : Finite (Fin n)), @Eq ℝ (@FMeasure.eval (Fin n) (@FMeasure.count (Fin n) (@Finset.univ (Fin n) (@Fintype.ofFinite (Fin n) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Fin n⟩, capture⟩)))) (fun i =>
                 (s i).t * Band.ell (s i).toBand)) (∑ i, Stamp.width (s i)) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q2 := @instHFiniteFixedOfFinite _ (@Finite.of_fintype (Fin n) (Fin.fintype n))
                  let q3 := fixed (Fin n)
                  let q7 := HMeasure.count (HFinset.univ q3)
                  let q8 := HFinset.pred (HMeasure.supp q7)
                  let q9 := opackOn q8 fun i => Slot.mu (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)
                    (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 i) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i)
                    (fixed Stamp)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) q3 i (Fin n) (Transfer.tr_std Type (Fin n)) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Fin n) q3 Transfer.Prog.empty i) (fixed Stamp) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i (fun i => PUnit.unit) y Transfer.Prog.models_empty h)
                    (Transfer.tr_std Type Stamp))))
                  have q41 := @instMulHy._proof_1 ℝ Real.instMul
                  have q51 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.tr_fact (IsHFinite q3) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                    (@Transfer.tr_std q1 Type _))) :); have q50 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (Fin n)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q3 _ (fun i =>
                    Fin n) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type (Fin n)) :); have q11 := (@Transfer.Prog.models_assumeProof q5.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q3) q2 (fun i => ⟨PUnit.unit, Fin n⟩) q6 q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@HFinset.univ._proof_2 _ q2) _ q11 :); have q13 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q3) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                    (GermKit.U.standard Type) Transfer.Prog.empty q3) (HFinset.univ q3) (fun i => ⟨PUnit.unit, Fin n⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin n) (Fintype.ofFinite (Fin n))) q10 q12 :);
                    have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 q3 (HFinset.univ q3)) _ q13 :); have q15 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q3)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q3) q7 (fun i => ⟨PUnit.unit, Fin n⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin n) (@Finset.univ (Fin n)
                    (Fintype.ofFinite (Fin n)))) q10 q14 :); have q42 : (∀ (q16 : NSA.Obj.El q3) (q17 : Reidx q5.stage) (q18 : ShelfModel.Sample → Fin n), Rep q17.stage (α := fun (i : ShelfModel.Sample) => Fin n) q16 q18 → Rep q17.stage
                                                               (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun
                                                               (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ)
                                                               (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (Slot.t (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun
                                                               (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16)
                                                               (fixed Stamp) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 q16) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun
                                                               (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp)) fun (j : ShelfModel.Stage) =>
                                                               Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) =>
                                                               s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp)) q3 q16 (Fin n) (Transfer.tr_std Type (Fin n)) fun
                                                               (y : ShelfModel.Sample → Fin n) (h : Rep j (α := fun (i : ShelfModel.Sample) => Fin n) q16 y) => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun
                                                               (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16)
                                                               (fixed Stamp)) (Transfer.Prog.fits (j := j) ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2)
                                                               (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                               Fin n) PUnit.unit (y i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16 (fun (i : ShelfModel.Sample) =>
                                                               PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp)))))) (Slot.ell (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) =>
                                                               Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp) (Transfer.doneClose
                                                               (Transfer.charge ShelfModel.Stage.first q3 q16) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) =>
                                                               s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp)) fun (j : ShelfModel.Stage) =>
                                                               Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) =>
                                                               s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp)) q3 q16 (Fin n) (Transfer.tr_std Type (Fin n)) fun
                                                               (y : ShelfModel.Sample → Fin n) (h : Rep j (α := fun (i : ShelfModel.Sample) => Fin n) q16 y) => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun
                                                               (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16)
                                                               (fixed Stamp)) (Transfer.Prog.fits (j := j) ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2)
                                                               (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                               Fin n) PUnit.unit (y i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16 (fun (i : ShelfModel.Sample) =>
                                                               PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp)))))) (fixed ℝ) (q41 (Slot.t (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun
                                                               (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16)
                                                               (fixed Stamp) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 q16) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun
                                                               (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp)) fun (j : ShelfModel.Stage) =>
                                                               Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) =>
                                                               s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp)) q3 q16 (Fin n) (Transfer.tr_std Type (Fin n)) fun
                                                               (y : ShelfModel.Sample → Fin n) (h : Rep j (α := fun (i : ShelfModel.Sample) => Fin n) q16 y) => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun
                                                               (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16)
                                                               (fixed Stamp)) (Transfer.Prog.fits (j := j) ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2)
                                                               (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                               Fin n) PUnit.unit (y i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16 (fun (i : ShelfModel.Sample) =>
                                                               PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp))))) (Slot.ell (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp)
                                                               (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp) (Transfer.doneClose
                                                               (Transfer.charge ShelfModel.Stage.first q3 q16) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) =>
                                                               s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp)) fun (j : ShelfModel.Stage) =>
                                                               Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) =>
                                                               s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp)) q3 q16 (Fin n) (Transfer.tr_std Type (Fin n)) fun
                                                               (y : ShelfModel.Sample → Fin n) (h : Rep j (α := fun (i : ShelfModel.Sample) => Fin n) q16 y) => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun
                                                               (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16)
                                                               (fixed Stamp)) (Transfer.Prog.fits (j := j) ((_ : PUnit.{1}) × Fin n) (fun (ρ : (_ : PUnit.{1}) × Fin n) => Stamp) (fun (ρ : (_ : PUnit.{1}) × Fin n) => s ρ.2)
                                                               (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                               Fin n) PUnit.unit (y i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Fin n) q3 Transfer.Prog.empty q16 (fun (i : ShelfModel.Sample) =>
                                                               PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp))))))) fun (i : ShelfModel.Sample) => HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                               (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (s (q18 i)).t) (Band.ell (s (q18 i)).toBand)).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) ()
                                                               (s (q18 i)).t) (Band.ell (s (q18 i)).toBand)).2) := (fun (q16 : NSA.Obj.El q3) (q17 : Reidx q5.stage) (q18 : ShelfModel.Sample → Fin n) (q19 : Rep q17.stage q16 q18) =>
                    have q27 := (fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → Fin n) (q22 : Rep q20 q16 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin n) q3 _ q16 _ q21
                    (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => s ρ.2) _ (fixed Stamp) _ q23 (@Transfer.tr_std q20 Type Stamp) :); (Transfer.doneBase q20 _ q24 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type (Fin n)) q25 :) :); have q28 := (Transfer.doneClose _ _ q27 :); let q29 := (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty q16) (fixed Stamp) q28 :); let q30 := (Slot.t q29 :); let q31 := (Slot.ell q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                    (fixed Stamp) _ q29 _ (fun i => s (q18 i)) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q28 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q3 _ q16 _ q18
                    (@Transfer.Prog.models_empty q17.stage) q19)) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q29) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q30 _ (fun i => (s
                    (q18 i)).t) (@Transfer.Prog.models_empty q17.stage) q33 :); let q35 := (Slot.I q29 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q29) _ q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                    Band) (fixed Band) _ q35 _ (fun i => (s (q18 i)).toBand) (@Transfer.Prog.models_empty q17.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 q35) _ q37 :);
                    have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q31 _ (fun i => Band.ell (s (q18 i)).toBand) q34 q38 :); (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q30 q31) _ q39 :) :);
                    have q43 := (opackOn_rep _ _ (fun i => Slot.mu (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)
                    (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 i) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i)
                    (fixed Stamp)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) q3 i (Fin n) (Transfer.tr_std Type (Fin n)) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Fin n) q3 Transfer.Prog.empty i) (fixed Stamp) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i (fun i => PUnit.unit) y Transfer.Prog.models_empty h)
                    (Transfer.tr_std Type Stamp))))) _ _ (fun i i_1 => (s i_1).t * Band.ell (s i_1).toBand) (@Transfer.tr_std q5.stage Type (Fin n)) (@Transfer.tr_std q5.stage Type ℝ) q42 q8 :); have q44 := (Transfer.Prog.models_push _
                    (fun ρ => ρ.1.2 → ℝ) (Arr q3 (fixed ℝ)) _ q9 _ (fun i i_1 => (s i_1).t * Band.ell (s i_1).toBand) q15 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q3 q7 q9) _ q44 :);
                    have q46 := (@Transfer.tr_std q5.stage ℝ (∑ i, Stamp.width (s i)) :); have q47 := (Transfer.tr_eq _ _ (hsum fun i => Slot.mu (Transfer.Prog.read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q3 i) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp)
                    (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Fin n) (fun ρ =>
                    Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) q3 i (Fin n) (Transfer.tr_std Type (Fin n)) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
                    ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ =>
                    s ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i) (fixed Stamp) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Fin n) q3 Transfer.Prog.empty i (fun i =>
                    PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Stamp))))) _ _ _ q45 q46 :); have q49 := (Transfer.finish _ _ q47 (fun (q48 : ShelfModel.Sample) => q0 (q6 q48)) :);
                    (Transfer.doneBase q5.stage _ q49 :) :); (Transfer.dischargeProof _ _ _ (id q2) _ q4 q50 :)
                  exact Transfer.doneClose _ _ q51); intro capture); rw [FMeasure.eval_count]; congr; exact Subsingleton.elim ..
  have leg : Legal f := by unfold f; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × Fin n) (fun ρ => Stamp) (fun ρ => s ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Fin n)
    (legal_auto Transfer.Prog.empty J) ‹Plot x›)
  have g := u.z.ev_pi_inj (u.band w).width leg live ap (by
    rw [Scale.sum_res (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
      (legal_auto Transfer.Prog.empty J) (Plot.app (leg J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
      (leg J) ‹Plot x›))))))) (
                                  fun i => by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := (Play.z u.toPlay).toParams
                                               let q3 := q2.toSettings
                                               let q4 := q3.G
                                               have q5 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                               let q8 := Tropic.Step.one q7
                                               have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) q8) (@Iff.refl _) (ScaleSeq.Q_gap q5)
                                               let q10 := Scale.v q3.r
                                               have q11 := Tropic.Step.cmp_link q7 q10 (ScaleSeq.Q 300000000) q8 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                               let q13 := Slot.t (f i)
                                               let q14 := Tropic.Step.zero q7
                                               have q16 := fun (q12 : Tropic.Good q7 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q7 true true q13) (Tropic.Op.ltNot q7 q14 q13) (Slot.t_pos (f i)) (Tropic.Step.of_zero q7 q13 true q12)
                                               let q18 := HB.ell (Slot.I (f i))
                                               have q20 := fun (q17 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I (f i)))
                                                 (Tropic.Step.of_zero q7 q18 true q17)
                                               have q21 := Tropic.Step.prod_nz q7 q13 q18 (q13 * Slot.ell (f i)) rfl q16 q20
                                               let q22 := Params.slotCap q2
                                               let q23 := Params.floorWide q2
                                               let q24 := Scale.v (Params.d q2)
                                               let q25 := Scale.v q3.h
                                               let q26 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q13 * Slot.ell (f i)) (Tropic.fork q7 2
                                                                                  (fun h => q13) fun h => q18)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q22) fun h => q22) (Tropic.fork q7 6 (fun h => q23)
                                                                                  (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q23) fun h => q24)))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h =>
                                                 Tropic.Step.cost q7 q24) fun h => q10) (Tropic.fork q7 11 (fun h => Tropic.Step.cost q7 q10) fun h => q25)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => Tropic.Step.cost q7 q25) fun h =>
                                                 Scale.v q4) (Tropic.fork q7 15 (fun h => Tropic.Step.cost q7 (Scale.v q4)) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 q13 q22) fun h => Tropic.Op.sub q7 q8 q18)))) }
                                               have q27 := Tropic.spot_intro q7 q26 1 (q13 * Slot.ell (f i)) 13 rfl rfl
                                               have q28 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (q13 * Slot.ell (f i))
                                               have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q26 2 q13 13 rfl rfl) _ _ (Tropic.spot_intro q7 q26 3 q18 13 rfl rfl) _ _ q27 q28 q21
                                               have q30 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q24) q10) q25) _ q29
                                               have q31 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q24) q10) q25)
                                               have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
                                               have q33 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
                                               have q34 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q26 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q33)
                                               let q35 := Scale.v q3.u
                                               have q36 := @Iff.mp _ (¬Tropic.Cmp q7 q35 q22 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                               let q37 := Tropic.Step.two q7
                                               have q38 := Tropic.spot_intro q7 q26 4 (Tropic.Step.cost q7 q22) 13 rfl rfl
                                               have q39 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q24) q10) q25)
                                               have q40 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q26 5 q22 13 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q36) q39
                                               have q43 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q13 q22)) (Tropic.Op.leSub q7 q13 q22) (And.right (And.right (live i)))
                                               have q44 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q7 q26 16 _ 13 rfl rfl) q43
                                               have q48 := fun (q41 : ¬Tropic.Promo q7 true q13 q22) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 5 q22 13 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 16))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _
                                                 (@Tropic.Lin.ofZero q7 q26 _ q13 _ (@Tropic.Lin.radd q7 q26 _ _ (@Tropic.spot_intro q7 q26 16 _ 13 rfl rfl) q22 _ (Tropic.spot_intro q7 q26 5 q22 13 rfl rfl) q13 _
                                                 (Tropic.spot_intro q7 q26 2 q13 13 rfl rfl) (@Tropic.Op.subRow q7 q13 q22))) _ q45 :);
                                                 (Tropic.Lin.finish q7 q26 true q13 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q26 2 q13 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 16))))) q46 0 (@Tropic.checked q7 q26 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 q13) (Slot.t_pos (f i))) :)
                                               have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                               have q50 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q26 2 q13 13 rfl rfl) _ _ (Tropic.spot_intro q7 q26 5 q22 13 rfl rfl) q49 q16 q39
                                               have q52 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 _ _ (@Tropic.spot_intro q7 q26 17 _ 13 rfl rfl) q18 _
                                                 (Tropic.spot_intro q7 q26 3 q18 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) (@Tropic.Op.subRow q7 q8 q18)))
                                               have q56 := fun (q54 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q8 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q8) (Slot.ell_lt (f i)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q8 q18)
                                                 (@Tropic.Step.sign_cover q7 _ q54))
                                               have q57 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q26 17 _ 13 rfl rfl) (Classical.byContradiction q56)
                                               have q60 := fun (q51 : ¬Tropic.Cmp q7 q37 q18 q8) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) q51 :); have q58 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q53 (Tropic.Pack.spot (Nat.pow 13 17)) q57 :);
                                                 (Tropic.Lin.finish q7 q26 true q18 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q7 q26 3 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 13 17)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 17)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0 (@Tropic.checked q7 q26 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos
                                                 (Slot.I (f i)))) :)
                                               have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 3 q18 13 rfl rfl) _ _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) (Classical.byContradiction q60) q20 q39
                                               have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
                                               have q63 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q34) _ q62
                                               have q64 := Tropic.checked q7 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                               have q66 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q23 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                               have q67 := @Iff.mp _ (¬Tropic.Cmp q7 q35 q23 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                               have q68 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q26 6 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q23)
                                                 (Tropic.Step.cmp_z _ _ _ _ q67) q39
                                               have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q26 _ q23 _ (@Tropic.spot_intro q7 q26 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q23 (Tropic.Mag.leftMark _ _ _ _ q32))) _ q68
                                               have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 _ _ (@Tropic.Mag.ofOne q7 q26 _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl))) _ q69
                                               have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q26 6 q23 13 rfl rfl) q66 q11 _ q70 (@Tropic.checked q7 q26 _ 13 rfl rfl)
                                               have q72 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q24 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                               have q73 := @Iff.mp _ (¬Tropic.Cmp q7 q35 q24 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                               have q74 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q26 8 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q24)
                                                 (Tropic.Step.cmp_z _ _ _ _ q73) q39
                                               have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q26 _ q24 _ (@Tropic.spot_intro q7 q26 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q24 q32)) _ q74
                                               have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 _ _ (@Tropic.Mag.ofOne q7 q26 _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl))) _ q75
                                               have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q26 8 q24 13 rfl rfl) q72 q11 _ q76 (@Tropic.checked q7 q26 _ 13 rfl rfl)
                                               have q79 := @Iff.mp _ (¬Tropic.Cmp q7 q24 q10 q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                               have q80 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q7 q26 10 q10 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 11 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q10)
                                                 (Tropic.Step.cmp_z _ _ _ _ q79) q39
                                               have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q26 _ q10 _ (@Tropic.spot_intro q7 q26 11 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q31))) _ q80
                                               have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 _ _ (@Tropic.Mag.ofOne q7 q26 _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl))) _ q81
                                               have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q26 10 q10 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@Params.gaps_d q2))) q11 _ q82 (@Tropic.checked q7 q26 _ 13 rfl rfl)
                                               have q84 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               have q85 := @Iff.mp _ (¬Tropic.Cmp q7 q10 q25 q8) (@Iff.refl _) (And.left (And.right q84))
                                               have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 _ _ (@Tropic.Mag.ofOne q7 q26 _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl))) _ (@Tropic.Mag.plus q7 q26 _ _
                                                 (@Tropic.Mag.marked q7 q26 _ q25 _ (@Tropic.spot_intro q7 q26 13 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q25 q31)) _ (@Tropic.Mag.weak q7 q26 _ q37 q25 _
                                                 (Tropic.spot_intro q7 q26 12 q25 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 13 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 q25) (@Tropic.Step.cmp_z q7 q10 q25 q8 q85) q39))
                                               have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q26 12 q25 13 rfl rfl) q85 q11 _ q86 (@Tropic.checked q7 q26 _ 13 rfl rfl)
                                               have q89 := Tropic.Mag.weak _ _ _ q37 _ _ (@Tropic.spot_intro q7 q26 14 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 15 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 _) (@Tropic.Step.cmp_z q7 q25 _ q8
                                                 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q84)))) q39
                                               have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q26 _ _ _ (@Tropic.spot_intro q7 q26 15 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q22 q33)) _ q89
                                               have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q26 _ _ (@Tropic.Mag.ofOne q7 q26 _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl))) _ q90
                                               have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 14 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (And.right q84))) q11 _ q91 (@Tropic.checked q7 q26 _ 13 rfl rfl)
                                               have q94 := fun (q1 : ¬Scale.Mod q4 (Slot.mu (f i))) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 0 q8 13 rfl rfl) _ _ q27 q1 q11 _ q63 q64 :);
                                                 have q78 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q71) q77 :); have q88 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q83) q87 :);
                                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q92) :)
                                               exact Classical.byContradiction q94)), sum])
  obtain ⟨x,rfl⟩ := (u.band w).link.cold.pin.surjective x
  have : x = 0 := by
    apply g
    ext i
    rw [Hom.eval_pi (hA := by exact fun I => plot_fun fun J r x a => Plot.app (Sheets.legal_X (Play.z u.toPlay).toSheets J) (Plot.app (leg J) ‹Plot x›))
      (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plates.legal_ev (Play.z u.toPlay).toPlates J) (Plot.app (leg J) ‹Plot x›)) (legal_auto (screen w) J)), Hom.eval_pi
      (hA := by exact fun I => plot_fun fun J r x a => Plot.app (Sheets.legal_X (Play.z u.toPlay).toSheets J) (Plot.app (leg J) ‹Plot x›))
      (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plates.legal_ev (Play.z u.toPlay).toPlates J) (Plot.app (leg J) ‹Plot x›)) (legal_auto (screen w) J))]
    obtain ⟨i,rfl⟩ := surj i
    rw [fi]
    apply (u.tile (s i)).cold.pin.injective
    have z := k i
    erw [Strip.ev, RC.Cold.Link.map_pin] at z
    rw [Hom.apply_zero, map_zero]
    exact z
  rw [this,map_zero]

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
