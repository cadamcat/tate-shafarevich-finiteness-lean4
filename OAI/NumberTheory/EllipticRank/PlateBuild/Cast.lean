-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Core
public import OAI.NumberTheory.EllipticRank.HX.Plate

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

/-- Targets are indexing types; single tag, coefficients integer vectors. Sensors for
(serial, handle); we'll require serial standard. -/
def font : Alphabet where
  Tag := PUnit
  Target := Type
  Coef _ a := a → ℤ
  Sensor _ := ULift (ℕ × ℕ)

def letters := std font

def tgt (A : NSA.Obj.{0}) : Target letters := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => Type) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A)
  (targets letters) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Type) (fun ρ => ρ.2) _ (targets letters) _ q4
                                                     (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :);
                                                     (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q6 :)
                                                   exact Transfer.doneClose _ _ q8))

def ix (a : Target letters) : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × font.Target) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => font.Target) (targets letters) Transfer.Prog.empty a)

@[simp] lemma ix_tgt (A) : ix (tgt A) = A := by (suffices q0 : ∀ (A : Type), A = A from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q4 A q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ A _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Type) (fun ρ => ρ.2) _ (targets letters) _ q7
                                                      (@Transfer.Prog.rep_readType q4 _ _ _ _ (@Transfer.Prog.models_push q4 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4) (@Transfer.tr_std q4 _ _))) :);
                                                      (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 1) Type) q9 :)
                                                    have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :);
                                                      have q14 := (Transfer.Prog.models_push _ (fun ρ => font.Target) (targets letters) _ (tgt A) _ (fun i => q2 i) (@Transfer.Prog.models_empty q1) q13 :);
                                                      have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2) _ _ q14 :); have q17 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (ix (tgt A)) _ _ _ q15 q3) (fun (q16 : ShelfModel.Sample) => q0
                                                      (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                                    exact Transfer.doneClose _ _ q20); clear A; intro A); rfl
@[simp] lemma tgt_ix (a) : tgt (ix a) = a := by (suffices q0 : ∀ (a : font.Target), a = a from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q4 (ix a) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ (ix a) _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Type) (fun ρ => ρ.2) _ (targets letters) _ q7
                                                      (@Transfer.Prog.rep_readType q4 _ _ _ _ (@Transfer.Prog.models_push q4 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4) (@Transfer.tr_std q4 _ _))) :);
                                                      (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 1) Type) q9 :)
                                                    have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → font.Target) (q3 : Rep q1 a q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => font.Target)
                                                      (targets letters) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Type) (GermKit.U.standard Type) _ (ix a) _ (fun i => q2 i) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :);
                                                      have q16 := (Transfer.tr_eq _ (fun i => font.Target) (tgt (ix a)) _ _ _ q15 q3 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :);
                                                      (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ (targets letters) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                            (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q19 :)
                                                    exact Transfer.doneClose _ _ q21); clear a; intro a); rfl
lemma tgt_surj : Function.Surjective tgt := fun a => ⟨_,tgt_ix a⟩
lemma tgt_inj : Function.Injective tgt := fun _ _ e => by simpa using congrArg ix e

def serial {a} (r : Sensor (s := letters) a) : ℕˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × font.Target) × font.Sensor (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => (delta% (delta% ρ.2).down.1)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × font.Target) (fun ρ => font.Sensor (delta% ρ.2)) (sensors a) (Transfer.Prog.push PUnit.{1} (fun ρ => font.Target) (targets letters) Transfer.Prog.empty a) r) (fixed ℕ) (by
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                                            (@Transfer.tr_std q1 Alphabet font) :); have q14 := (fun (q2 : ShelfModel.Sample → font.Target) (q3 : Rep q1 a q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target)
                                                            (targets letters) _ a _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1)
                                                            (q8 : (i : ShelfModel.Sample) → font.Sensor (q2 (q7.run i))) (q9 : Rep q7.stage r q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => font.Target) (targets letters) _ a _
                                                            (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => font.Sensor ρ.2)
                                                            (sensors a) _ r _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.down.1) _ (fixed ℕ) _ q11 (@Transfer.tr_std q7.stage Type ℕ) :);
                                                            (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (sensors a) _ _ q6 q13 :) :);
                                                            (Transfer.dischargeFixed _ _ (targets letters) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                               (@Transfer.tr_std q1 _ _))) q14 :)
                                                          exact Transfer.doneClose _ _ q16))
def handle {a} (r : Sensor (s := letters) a) : ℕˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × font.Target) × font.Sensor (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => (delta% (delta% ρ.2).down.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × font.Target) (fun ρ => font.Sensor (delta% ρ.2)) (sensors a) (Transfer.Prog.push PUnit.{1} (fun ρ => font.Target) (targets letters) Transfer.Prog.empty a) r) (fixed ℕ) (by
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                                            (@Transfer.tr_std q1 Alphabet font) :); have q14 := (fun (q2 : ShelfModel.Sample → font.Target) (q3 : Rep q1 a q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target)
                                                            (targets letters) _ a _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1)
                                                            (q8 : (i : ShelfModel.Sample) → font.Sensor (q2 (q7.run i))) (q9 : Rep q7.stage r q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => font.Target) (targets letters) _ a _
                                                            (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => font.Sensor ρ.2)
                                                            (sensors a) _ r _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.down.2) _ (fixed ℕ) _ q11 (@Transfer.tr_std q7.stage Type ℕ) :);
                                                            (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.discharge _ _ (sensors a) _ _ q6 q13 :) :);
                                                            (Transfer.dischargeFixed _ _ (targets letters) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                               (@Transfer.tr_std q1 _ _))) q14 :)
                                                          exact Transfer.doneClose _ _ q16))

def issue (a : Target letters) (n x : ℕˢ) : Sensor a := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ULift.{1, 0} (ℕ × ℕ)) (fun ρ => { down := ((delta% (delta% ρ.1).2), (delta% ρ.2)) }) (Transfer.Prog.push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) (sensors a) (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             have q20 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                               (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Alphabet font) :); have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) =>
                                                               have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (fun (q4 : ShelfModel.Sample → ℕ)
                                                               (q5 : Rep q1 x q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q4 q8 q5 :); have q14 := (fun (q6 : ShelfModel.Sample → font.Target)
                                                               (q7 : Rep q1 a q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets letters) _ a _ q6 q10 q7 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               ρ.1.2.Sensor ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ULift.{1, 0} (ℕ × ℕ)) (fun ρ => { down := (ρ.1.2, ρ.2) }) _ (sensors a) _ q9 q12 :);
                                                               (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ (targets letters) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                               (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                                             exact Transfer.doneClose _ _ q20))

@[simp] lemma serial_issue (a n x) : serial (issue a n x) = n := by (suffices q0 : ∀ (a : font.Target) (n x : ℕ), { down := (n, x) : ULift.{1, 0} (ℕ × ℕ) }.down.1 = n from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q4 := targets letters
                                                                        let q18 := issue a n x
                                                                        have q25 := fun (q9 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                          (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 Alphabet font) :); have q23 := (fun (q10 : ShelfModel.Sample → font.Target) (q11 : Rep q9 a q10) =>
                                                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q4 _ a _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                          ρ.1.2.Sensor ρ.2) _ _ q13 :); have q22 := (fun (q15 : Reidx q9) (q16 : (i : ShelfModel.Sample) → font.Sensor (q10 (q15.run i))) (q17 : Rep q15.stage q18 q16) =>
                                                                          have q19 := (Transfer.Prog.models_push _ (fun ρ => font.Target) q4 _ a _ (fun i => q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :);
                                                                          have q20 := (Transfer.Prog.models_push _ (fun ρ => font.Sensor ρ.2) (sensors a) _ q18 _ q16 q19 q17 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                                                          ρ.2.down.1) _ (fixed ℕ) _ q20 (@Transfer.tr_std q15.stage Type ℕ) :); (Transfer.doneBase q15.stage _ q21 :) :); (Transfer.discharge _ _ (sensors a) _ _ q14 q22 :) :);
                                                                          (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9)
                                                                             (@Transfer.tr_std q9 _ _))) q23 :)
                                                                        have q46 := fun (q27 : ShelfModel.Stage) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                          (@Transfer.Prog.models_empty q27) (@Transfer.tr_std q27 Alphabet font) :); have q44 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q27 n q28) =>
                                                                          have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q42 := (fun (q30 : ShelfModel.Sample → ℕ)
                                                                          (q31 : Rep q27 x q30) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q30 q34 q31 :); have q40 := (fun
                                                                          (q32 : ShelfModel.Sample → font.Target) (q33 : Rep q27 a q32) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q4 _ a _ q32 q36 q33 :);
                                                                          have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.fits _ (fun ρ => ULift.{1, 0} (ℕ × ℕ)) (fun ρ =>
                                                                          { down := (ρ.1.2, ρ.2) }) _ (sensors a) _ q35 q38 :); (Transfer.doneBase q27 _ q39 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q27 _ _ _ _
                                                                          (@Transfer.Prog.models_push q27 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27) (@Transfer.tr_std q27 _ _))) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q27 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type ℕ) q44 :)
                                                                        have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → font.Target) (q3 : Rep q1 a q2) => have q26 := (Transfer.Prog.models_push _
                                                                          (fun ρ => font.Target) q4 _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q57 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) =>
                                                                          have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q55 := (fun (q7 : ShelfModel.Sample → ℕ)
                                                                          (q8 : Rep q1 x q7) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q7 q47 q8 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (Transfer.doneClose _ _ q46) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => font.Sensor ρ.2) (sensors a) _ q18 _ (fun i =>
                                                                          { down := (q5 i, q7 i) }) q26 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q50 :); have q53 := (fun
                                                                          (q52 : ShelfModel.Sample) => q0 (q2 q52) (q5 q52) (q7 q52) :); have q54 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (serial q18) _ _ _ q51 q6) q53 :);
                                                                          (Transfer.doneBase q1 _ q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q1 Type ℕ) q57 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                                                                     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q59 :)
                                                                        exact Transfer.doneClose _ _ q61); clear a n x; intro a n x); rfl
@[simp] lemma handle_issue (a n x) : handle (issue a n x) = x := by (suffices q0 : ∀ (a : font.Target) (n x : ℕ), { down := (n, x) : ULift.{1, 0} (ℕ × ℕ) }.down.2 = x from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q4 := targets letters
                                                                        let q18 := issue a n x
                                                                        have q25 := fun (q9 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                          (@Transfer.Prog.models_empty q9) (@Transfer.tr_std q9 Alphabet font) :); have q23 := (fun (q10 : ShelfModel.Sample → font.Target) (q11 : Rep q9 a q10) =>
                                                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q4 _ a _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                          ρ.1.2.Sensor ρ.2) _ _ q13 :); have q22 := (fun (q15 : Reidx q9) (q16 : (i : ShelfModel.Sample) → font.Sensor (q10 (q15.run i))) (q17 : Rep q15.stage q18 q16) =>
                                                                          have q19 := (Transfer.Prog.models_push _ (fun ρ => font.Target) q4 _ a _ (fun i => q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :);
                                                                          have q20 := (Transfer.Prog.models_push _ (fun ρ => font.Sensor ρ.2) (sensors a) _ q18 _ q16 q19 q17 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
                                                                          ρ.2.down.2) _ (fixed ℕ) _ q20 (@Transfer.tr_std q15.stage Type ℕ) :); (Transfer.doneBase q15.stage _ q21 :) :); (Transfer.discharge _ _ (sensors a) _ _ q14 q22 :) :);
                                                                          (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9)
                                                                             (@Transfer.tr_std q9 _ _))) q23 :)
                                                                        have q46 := fun (q27 : ShelfModel.Stage) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                          (@Transfer.Prog.models_empty q27) (@Transfer.tr_std q27 Alphabet font) :); have q44 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q27 n q28) =>
                                                                          have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q42 := (fun (q30 : ShelfModel.Sample → ℕ)
                                                                          (q31 : Rep q27 x q30) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q30 q34 q31 :); have q40 := (fun
                                                                          (q32 : ShelfModel.Sample → font.Target) (q33 : Rep q27 a q32) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) q4 _ a _ q32 q36 q33 :);
                                                                          have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.fits _ (fun ρ => ULift.{1, 0} (ℕ × ℕ)) (fun ρ =>
                                                                          { down := (ρ.1.2, ρ.2) }) _ (sensors a) _ q35 q38 :); (Transfer.doneBase q27 _ q39 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q27 _ _ _ _
                                                                          (@Transfer.Prog.models_push q27 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27) (@Transfer.tr_std q27 _ _))) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q27 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type ℕ) q44 :)
                                                                        have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → font.Target) (q3 : Rep q1 a q2) => have q26 := (Transfer.Prog.models_push _
                                                                          (fun ρ => font.Target) q4 _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q57 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) =>
                                                                          have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q55 := (fun (q7 : ShelfModel.Sample → ℕ)
                                                                          (q8 : Rep q1 x q7) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q7 q47 q8 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (Transfer.doneClose _ _ q46) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => font.Sensor ρ.2) (sensors a) _ q18 _ (fun i =>
                                                                          { down := (q5 i, q7 i) }) q26 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q50 :); have q53 := (fun
                                                                          (q52 : ShelfModel.Sample) => q0 (q2 q52) (q5 q52) (q7 q52) :); have q54 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (handle q18) _ _ _ q51 q8) q53 :);
                                                                          (Transfer.doneBase q1 _ q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q1 Type ℕ) q57 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                                                                     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q59 :)
                                                                        exact Transfer.doneClose _ _ q61); clear a n x; intro a n x); rfl

/-- Target for a Little wire. -/
@[implicit_reducible] def port {D} (A : Wire D) := tgt A.ix

lemma legal_port {D} : Legal (@port D) := by unfold port; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × Type) (fun ρ => Type) (fun ρ => ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
  (legal_auto Transfer.Prog.empty J) (Plot.app (Wire.legal_ix J) ‹Plot x›))

variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable (p : Plate h X)

/-- Decode a sensor: bottom at serial 0; otherwise browse. -/
def issueText : ℕ → ∀ A : Wire D, ℕˢ → (on h X A).Sub
| 0 => fun _ _ => ⊥
| n+1 => p.browse n

def text (A : Wire D) (n x : ℕˢ) := issueText p (Function.invFun std n) A x

lemma text_std (A : Wire D) (n : ℕ) (x) : text p A (std n) x = issueText p n A x := by
  rw [text,Function.leftInverse_invFun std_injective]

lemma legal_issueText (n) : Legal (issueText p n) := by
  (cases n <;> unfold issueText; exacts [fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Obj.Sub.legal_bot J_1) (Plot.app (Plot.app (Plot.app (legal_on J_1) (plot_proof fun i => h)) (legal_auto X J_1)) (Plot.app
     (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))), (by rename_i p4_1; exact fun I => p.legal_browse p4_1 I)])

/-- Sensor interpretation. -/
def body (A : Wire D) (r : Sensor (port A)) :=
  text p A (serial r) (handle r)

lemma body_issue (A : Wire D) (n : ℕ) (x) :
    body p A (issue (port A) (std n) x) = issueText p n A x := by
  simp [body,text_std]

/-- Checking a serial/handle pair: serial standard, target small, decoded cut tight. -/
def Printed (I : NSA.Obj.{0}) (n x : ℕˢ) :=
  (∃ k, n = std k) ∧ ∃ _small : D.Small I, p.Tight (text p ⟨I⟩ n x)

/-- Admissible sensor. -/
def Valid {a : Target letters} (r : Sensor a) := Printed p (ix a) (serial r) (handle r)

lemma valid_small {I} {r : Sensor (tgt I)} (hr : Valid p r) : D.Small I :=
  (show Printed p I _ _ from by simpa only [Valid,ix_tgt] using hr).2.choose

lemma valid_iff {A : Wire D} {r : Sensor (port A)} :
    Valid p r ↔ (∃ k, serial r = std k) ∧ p.Tight (body p A r) := by
  rw [Valid,show ix (port A) = A.ix from ix_tgt _,Printed]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨A.small,h⟩⟩

/-- Legal truncated decoder. -/
def picker : ℕ → ∀ (A : Wire D), ℕˢ → ℕˢ → (on h X A).Sub
| 0 => fun A _ => issueText p 0 A
| k+1 => fun A n x =>
  if n = std (k+1 : ℕ) then issueText p (k+1) A x else picker k A n x

lemma legal_picker (k) : Legal (picker p k) := by
  induction k with
  | zero => unfold picker; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (legal_issueText p 0 J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))
  | succ k ih =>
    unfold picker
    generalize picker p k = f at *
    exact fun I =>
            plot_fun fun J r x a =>
              plot_fun fun J_1 r x_1 a =>
                plot_fun fun J_2 r_1 x_2 a =>
                  plot_ite
                    (Plot.app
                      (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto (fixed ℕ) J_2))
                        (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                      (legal_auto (std (k + 1)) J_2))
                    (Plot.app
                      (Plot.app (legal_issueText p (k + 1) J_2)
                        (Plot.app (Plot.asLegal ‹Plot x› J_2)
                          (Plot.app (legal_ieval_const r J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                      ‹Plot x_2›)
                    (Plot.app
                      (Plot.app
                        (Plot.app (ih J_2)
                          (Plot.app (Plot.asLegal ‹Plot x› J_2)
                            (Plot.app (legal_ieval_const r J_2)
                              (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                        (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                      ‹Plot x_2›)

private lemma pick (A : Wire D) (k l : ℕ) (hl : l ≤ k) (x) :
    picker p k A (std l) x = text p A (std l) x := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hl
    rw [picker,text_std]
  | succ k ih =>
    simp only [picker,std_inj]
    split
    · subst l; rw [text_std]
    · exact ih (by omega)

/-- Uniform standard bound for internal codes over sparse probes. -/
private lemma uniform (P : Probe) (n : P → ℕˢ) (hn : ∀ i, ∃ l, n i = std l)
    (pn : Plot n) :
    ∃ k : ℕ, ∀ i, ∃ l ≤ k, n i = std l := by
  cases isEmpty_or_nonempty P
  · exact ⟨0, fun i => isEmptyElim i⟩
  rename_i ne
  have : HFinite P := Testable.finite
  have q : Legal n := by exact fun I => Plot.asLegal pn I
  obtain ⟨i,g⟩ : ∃ i, ∀ j, n j ≤ n i := by
    obtain ⟨f,hf⟩ := q.internal
    rw [hf]; (suffices qqq0 : ∀ (capture : Type 3), Finite capture → Nonempty capture → ∀ (f : capture → ℕ), ∃ i, ∀ (j : capture), f j ≤ f i from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have qq49 := fun (qq1 : ShelfModel.Stage) => have qq47 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 P.obj qq2) => have qq4 := (Transfer.tr_fact (IsHFinite P.obj) _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _
                   (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) :); have qq46 := (fun (qq5 : Reidx qq1) (qq6 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq5.run i))) => have qq44 := (fun
                   (qq7 : Reidx qq5.stage) (qq8 : ∀ (i : ShelfModel.Sample), Nonempty (qq2 (qq5.run (qq7.run i)))) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq5.run
                   (qq7.run i))) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx (Rep.reidx qq3 qq5) qq7) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq9
                   (@Transfer.tr_std qq7.stage Type ℕ) :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq10 :); have qq42 := (fun (qq12 : Reidx qq7.stage) (qq13 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq7.run
                   (qq12.run i))) → ℕ) (qq14 : Rep qq12.stage f qq13) => have qq15 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq5) qq7) qq12 :); have qq36 := (fun (qq16 : NSA.Obj.El P.obj) (qq17 : Reidx qq12.stage)
                   (qq18 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq7.run (qq12.run (qq17.run i))))) (qq19 : Rep qq17.stage qq16 qq18) => have qq34 := (fun (qq20 : NSA.Obj.El P.obj) (qq21 : Reidx qq17.stage)
                   (qq22 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq7.run (qq12.run (qq17.run (qq21.run i)))))) (qq23 : Rep qq21.stage qq20 qq22) => have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                   (Type 3)) _ P.obj _ (fun i => qq2 (qq5.run (qq7.run (qq12.run (qq17.run (qq21.run i)))))) (@Transfer.Prog.models_empty qq21.stage) (@Rep.reidx _ _ _ P.obj _ (Rep.reidx qq15 qq17) qq21) :);
                   have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) qq24 (@Transfer.tr_std qq21.stage Type ℕ) :); have qq26 := (Rep.reidx
                   (@Rep.reidx _ _ _ f qq13 qq14 qq17) qq21 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr P.obj (fixed ℕ)) _ f _ (fun i => qq13 (qq17.run (qq21.run i))) qq25 qq26 :);
                   have qq28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ qq20 _ qq22 qq27 qq23 :); have qq29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj (fixed ℕ) f qq20) _ qq28 :);
                   have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval f qq20) _ (fun i => qq13 (qq17.run (qq21.run i)) (qq22 i)) (@Transfer.Prog.models_empty qq21.stage) qq29 :);
                   have qq31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj (fixed ℕ) f qq16) _ (@Transfer.Prog.models_push _ _ _ _ _ qq16 _ _ qq27 (@Rep.reidx _ _ _ qq16 qq18 qq19 qq21)) :);
                   have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval f qq16) _ (fun i => qq13 (qq17.run (qq21.run i)) (qq18 (qq21.run i))) qq30 qq31 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
                   ρ.1.2 ≤ ρ.2) _ _ qq32 :) :); (@Transfer.tr_all qq17.stage P.obj (fun i => qq2 (qq5.run (qq7.run (qq12.run (qq17.run i))))) (fun j => ieval f j ≤ ieval f qq16) (fun i j => qq13 (qq17.run i) j ≤ qq13 (qq17.run i) (qq18 i))
                   (Rep.reidx qq15 qq17) qq34 :) :); have qq37 := (Transfer.tr_ex _ _ (fun i => ∀ (j : NSA.Obj.El P.obj), ieval f j ≤ ieval f i) (fun i i_1 => ∀ (j : qq2 (qq5.run (qq7.run
                   (qq12.run i)))), qq13 i j ≤ qq13 i i_1) qq15 qq36 :); have qq40 := (fun (qq38 : ShelfModel.Sample) => qqq0 _ (qq6 (qq7.run (qq12.run qq38))) (qq8 (qq12.run qq38)) (qq13 qq38) :); (Transfer.doneBase qq12.stage _
                   (Transfer.finish _ _ qq37 qq40) :) :); (Transfer.discharge _ _ (NSA.Arr P.obj (fixed ℕ)) _ _ qq11 qq42 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ (Rep.reidx qq3 qq5)) qq44 :) :);
                   (Transfer.dischargeProof _ _ _ this _ qq4 qq46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq47 :)
                 exact Transfer.doneClose _ _ qq49); clear ne this f hf; intro capture this ne f); exact Finite.exists_max _
  obtain ⟨k,e⟩ := hn i

  refine ⟨k,fun j => ?_⟩
  obtain ⟨l,t⟩ := hn j
  exact ⟨l,by simpa [e,t] using g j,t⟩

/-- Legal version of `body` on valid sensors. -/
def readValid (A : Wire D) (r : Sensor (port A)) (_ : Valid p r) :=
  body p A r

lemma legal_readValid : Legal (readValid p) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Little.Wire D), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Sensor (port (x i))), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Valid p (x_1 i)), Plot x_2 → Plot fun i => readValid p (x i)
    (x_1 i) (x_2 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => p4h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j))
    (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun T A hA r hr v hv => (?_ : Plot fun i => readValid p (A i) (r i) (v i))
  obtain ⟨k,g⟩ := uniform T (fun i => serial (r i)) (fun i => (v i).1) (by exact Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × font.Target) × font.Sensor ρ.2) (fun ρ => ℕ) (fun ρ => ρ.2.down.1) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × font.Target) (fun ρ => font.Sensor ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => font.Target) (legal_auto Transfer.Prog.empty T) (Plot.app (legal_port T) hA)) hr))
  have e : (fun i => readValid p (A i) (r i) (v i)) =
      fun i => picker p k (A i) (serial (r i)) (handle (r i)) := by
    funext i
    obtain ⟨l,h,e⟩ := g i
    rw [readValid,body,e,pick _ _ _ _ h]
  rw [e]; exact Plot.app (Plot.app (Plot.app (legal_picker p k T) hA) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × font.Target) × font.Sensor ρ.2) (fun ρ => ℕ) (fun ρ => ρ.2.down.1) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × font.Target) (fun ρ => font.Sensor ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => font.Target) (legal_auto Transfer.Prog.empty T) (Plot.app (legal_port T) hA)) hr))) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × font.Target) × font.Sensor ρ.2) (fun ρ => ℕ) (fun ρ => ρ.2.down.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × font.Target) (fun ρ => font.Sensor ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => font.Target)
    (legal_auto Transfer.Prog.empty T) (Plot.app (legal_port T) hA)) hr))

/-- Zero-test sensor. -/
abbrev eye (A : Wire D) := issue (port A) (std (0:ℕ)) 0

lemma legal_eye : Legal (@eye D) := by unfold eye; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ULift.{1, 0} (ℕ × ℕ)) (fun ρ => { down := (ρ.1.2, ρ.2) }) (legal_auto
  (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (std 0)) 0) J)

lemma body_eye (A : Wire D) : body p A (eye A) = ⊥ := body_issue p A 0 _

lemma valid_eye (A : Wire D) : Valid p (eye A) := by
  rw [valid_iff,body_eye]
  exact ⟨⟨_,serial_issue ..⟩,p.tight_bot A⟩

/-- Legal selection of valid sensors naming a family of tight cuts on a probe. -/
lemma encode {P : Probe} (A : P → Wire D)
    {U : ∀ i, (on h X (A i)).Sub} (t : ∀ i, p.Tight (U i))
    (ha : Legal A) (hu : Legal U) :
    ∃ r : ∀ i, Sensor (port (A i)), Legal r ∧
      (∀ i, Valid p (r i)) ∧ ∀ i, body p (A i) (r i) = U i := by
  obtain ⟨n,g⟩ := p.enum_all ha hu t
  obtain ⟨f,l⟩ := g n le_rfl
  have e (i) : body p (A i) (issue _ (std (n+1)) (f i)) = U i :=
    (body_issue ..).trans (l i)
  exact ⟨_,by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ULift.{1, 0} (ℕ × ℕ)) (fun ρ => { down := (ρ.1.2, ρ.2) }) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (std (n + 1))) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)), fun i => (valid_iff p).mpr ⟨⟨_,serial_issue ..⟩,by rw [e];exact t i⟩,e⟩

end OAI.NumberTheory.EllipticRank.PlateBuild
