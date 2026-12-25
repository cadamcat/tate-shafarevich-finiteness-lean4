-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.SAM.Clock
public import OAI.NumberTheory.EllipticRank.Geo.Folio
public import OAI.NumberTheory.EllipticRank.Geo.Clarity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open scoped SAM.Clock

def Nbar (p : (fixed Stage)) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.N (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                          exact Transfer.doneClose _ _ q8))
def Abar (p : (fixed Stage)) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Nat.cast (Stage.A (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Stage.A ρ.2)) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                            (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                          exact Transfer.doneClose _ _ q8))
def reso (p : (fixed Stage)) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.precision (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.precision ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                            (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                          exact Transfer.doneClose _ _ q8))

/-- Synchronize stage sizes with SAM parameters. -/
class Track (p : (fixed Stage)) (G : Scale) where
  dial : SAM.Clock G
  rate : Nbar p = (dial.q : ℝˢ)^128
  turn : (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * (delta% ρ.2).half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
              exact Transfer.doneClose _ _ q8))) = dial.N
  tolerance : (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => (Stage.e (delta% ρ.2)).s ^ 2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) ((fun ρ => (Stage.e ρ.2).s ^ 2 : ((_ : PUnit.{1}) × Stage → ℝ)) :) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                     (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                   exact Transfer.doneClose _ _ q8))) ≤ (dial.M : ℝˢ)⁻¹

abbrev meter (p : (fixed Stage)) (G : Scale) [Track p G] := Track.dial p (G:=G)

abbrev Steps (p : (fixed Stage)) : NSA.Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)

def Rows (p : (fixed Stage)) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => Stage.rows (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.rows ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                          exact Transfer.doneClose _ _ q8))
def tests (p : (fixed Stage)) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => Stage.tests (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.tests ρ.2) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                             (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                           exact Transfer.doneClose _ _ q8))
def bands (p : (fixed Stage)) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (Stage.e (delta% ρ.2)).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => (Stage.e ρ.2).d) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                             (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                           exact Transfer.doneClose _ _ q8))

def cols {p : (fixed Stage)} (f : Steps p) : ℕˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => Rise.cols (Step.r (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step
  (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (fixed ℕ) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step
                                                          (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i))
                                                          (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _
                                                          (fun ρ => ℕ) (fun ρ => Rise.cols (Step.r ρ.2)) _ (fixed ℕ) _ q8 (@Transfer.tr_std q4.stage Type ℕ) :); (Transfer.doneBase q4.stage _ q9 :) :);
                                                          have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          Step ρ.2) _ _ q11 :); (Transfer.discharge _ _ _ _ _ q12 q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q13 :)
                                                        exact Transfer.doneClose _ _ q15))

namespace Track

open scoped Stage Rise

variable (p : (fixed Stage))

theorem A_rule : Abar p = Nbar p ^ 500 := by
  (suffices q0 : ∀ (p : Stage), Nat.cast (Stage.A p) = Stage.N p ^ 500 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Stage) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q5 (@Transfer.Prog.models_empty q4) q6 :);
        have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Stage.A ρ.2)) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Stage) q9 :)
      have q14 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 500 (Nbar p)
      have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Stage) (q17 : Rep q15 p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (fixed ℝ) _ q18 (@Transfer.tr_std q15 Type ℝ) :); (Transfer.doneBase q15 _ q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stage) q20 :)
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q12 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nbar p) _ (fun i => Stage.N (q2 i)) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.tr_eq _ _ (Abar p) _ _ _ q13
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q24) :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0 (q2 q26)) :); (Transfer.doneBase q1 _ q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q28 :)
      exact Transfer.doneClose _ _ q30); clear p A_rule; intro p); exact p.cast_A

theorem rows_rule :
    (Rows p : ℝˢ) = Abar p ^ 64 := by (suffices q0 : ∀ (p : Stage), Nat.cast (Stage.rows p) = HPow.hPow (α := ℝ) (Nat.cast (Stage.A p)) (OfNat.ofNat (nat_lit 64)) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Stage) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q5
                                            (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.rows ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Stage) q9 :)
                                          have q16 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 64 (Abar p)
                                          have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Stage) (q19 : Rep q17 p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                            (fixed Stage) _ p _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Stage.A ρ.2)) _ (fixed ℝ) _ q20
                                            (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stage) q22 :)
                                          have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                            (Rows p) _ (fun i => Stage.rows (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (Rows p)) _ q14 :);
                                            have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Abar p) _ (fun i => Nat.cast (Stage.A
                                            (q2 i))) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.tr_eq _ _ (hnatCast (Rows p)) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q26) :);
                                            have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
                                          exact Transfer.doneClose _ _ q32); clear p rows_rule; intro p); exact p.cast_rows

theorem reso_rule : reso p = Abar p ^ 4000 := by
  (suffices q0 : ∀ (p : Stage), Stage.precision p = Nat.cast (Stage.A p) ^ 4000 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Stage) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q5 (@Transfer.Prog.models_empty q4) q6 :);
        have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.precision ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Stage) q9 :)
      have q14 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 4000 (Abar p)
      have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Stage) (q17 : Rep q15 p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Stage.A ρ.2)) _ (fixed ℝ) _ q18 (@Transfer.tr_std q15 Type ℝ) :); (Transfer.doneBase q15 _ q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stage) q20 :)
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q12 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Abar p) _ (fun i => Nat.cast (Stage.A (q2 i))) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.tr_eq _ _ (reso p) _ _ _ q13
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q24) :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0 (q2 q26)) :); (Transfer.doneBase q1 _ q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q28 :)
      exact Transfer.doneClose _ _ q30); clear p reso_rule; intro p); rfl

theorem tests_rule :
    (tests p : ℝˢ) = Abar p ^ 400 := by (suffices q0 : ∀ (p : Stage), Nat.cast (Stage.tests p) = HPow.hPow (α := ℝ) (Nat.cast (Stage.A p)) (OfNat.ofNat (nat_lit 400)) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Stage) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q5
                                              (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.tests ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :);
                                              (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Stage) q9 :)
                                            have q16 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 400 (Abar p)
                                            have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Stage) (q19 : Rep q17 p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                              (fixed Stage) _ p _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Stage.A ρ.2)) _ (fixed ℝ) _ q20
                                              (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stage) q22 :)
                                            have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                              (tests p) _ (fun i => Stage.tests (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (tests p)) _ q14 :);
                                              have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Abar p) _ (fun i => Nat.cast (Stage.A
                                              (q2 i))) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.tr_eq _ _ (hnatCast (tests p)) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q26) :);
                                              have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
                                            exact Transfer.doneClose _ _ q32); clear p tests_rule; intro p); exact Nat.cast_pow ..

theorem bands_rule :
    (bands p : ℝˢ) = Nbar p ^ 200 := by (suffices q0 : ∀ (p : Stage), Nat.cast (Stage.e p).d = Stage.N p ^ 200 from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Stage) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q5
                                              (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => (Stage.e ρ.2).d) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :);
                                              (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Stage) q9 :)
                                            have q16 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 200 (Nbar p)
                                            have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Stage) (q19 : Rep q17 p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                              (fixed Stage) _ p _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.N ρ.2) _ (fixed ℝ) _ q20 (@Transfer.tr_std q17 Type ℝ) :);
                                              (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stage) q22 :)
                                            have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                              (bands p) _ (fun i => (Stage.e (q2 i)).d) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (bands p)) _ q14 :);
                                              have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nbar p) _ (fun i => Stage.N (q2 i))
                                              (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.tr_eq _ _ (hnatCast (bands p)) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q26) :); have q29 := (Transfer.finish _ _ q27 (fun
                                              (q28 : ShelfModel.Sample) => q0 (q2 q28)) :); (Transfer.doneBase q1 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
                                            exact Transfer.doneClose _ _ q32); clear p bands_rule; intro p); exact p.cast_d

theorem cols_rule {p : (fixed Stage)} (f : Steps p) :
    (cols f : ℝˢ) ≤ Rows p := by
  (suffices q0 : ∀ {p : Stage} (f : Step p), LE.le (α := ℝ) (Nat.cast (Rise.cols (Step.r f))) (Nat.cast (Stage.rows p)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q21 := fun (q7 : ShelfModel.Stage) => have q19 := (fun (q8 : ShelfModel.Sample → Stage) (q9 : Rep q7 p q8) => have q16 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Step (q8 (q10.run i)))
        (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rise.cols (Step.r ρ.2)) _ (fixed ℕ) _ q14 (@Transfer.tr_std q10.stage Type ℕ) :);
        (Transfer.doneBase q10.stage _ q15 :) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Step ρ.2) _ _ q17 :); (Transfer.discharge _ _ _ _ _ q18 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Stage) q19 :)
      have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Stage) (q30 : Rep q28 p q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q29
        (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.rows ρ.2) _ (fixed ℕ) _ q31 (@Transfer.tr_std q28 Type ℕ) :); (Transfer.doneBase q28 _ q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Stage) q33 :)
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q44 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2)
        (Steps p) _ f _ q5 q22 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q5 i)))
        (@Transfer.Prog.models_empty q4.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (cols f)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (cols f)) _ (fun i => Nat.cast (Rise.cols (Step.r (q5 i)))) (@Transfer.Prog.models_empty q4.stage) q26 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q22 :); have q37 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (Rows p) _ (fun i => Stage.rows (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (Rows p)) _ q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Rows p)) _ (fun i => Nat.cast (Stage.rows (q2 (q4.run i)))) q27 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :);
        have q42 := (fun (q41 : ShelfModel.Sample) => @q0 (q2 (q4.run q41)) (q5 q41) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q40 q42) :) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q45 :); (Transfer.discharge _ _ _ _ _ q46 q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q47 :)
      exact Transfer.doneClose _ _ q49); clear p f; intro p f)
  exact f.r.cols_le.trans (mul_le_of_le_one_left (by positivity) f.r.beta_rule.2)

instance : HFinite (Steps p) := by unfold Steps; (suffices q0 : ∀ (p : Stage), Finite (Step p) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     let q4 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                                     have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                       (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type) (GermKit.U.standard Type) _ q4 _ (fun i => Step (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q7 :);
                                                       have q10 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite q4) _ q8) (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q11 :)
                                                     exact Transfer.doneClose _ _ q13); clear p instHFiniteSteps; intro p); infer_instance

theorem step_rule :
    (hcard (Steps p) : ℝˢ) ≤ Abar p ^ 3 := by
  (suffices q0 : ∀ (p : Stage), Nat.cast (Nat.card (Step p)) ≤ HPow.hPow (α := ℝ) (Nat.cast (Stage.A p)) (OfNat.ofNat (nat_lit 3)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Steps p))
      have q11 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 3 (Abar p)
      have q19 := fun (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → Stage) (q14 : Rep q12 p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Stage.A ρ.2)) _ (fixed ℝ) _ q15 (@Transfer.tr_std q12 Type ℝ) :); (Transfer.doneBase q12 _ q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stage) q17 :)
      have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Steps p) _ (fun i => Step (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Steps p)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Steps p)) _ (fun i => Nat.card (Step (q2 i)))
        (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard (Steps p))) _ (fun i => Nat.cast (Nat.card (Step (q2 i)))) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q9) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q5 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Abar p) _ (fun i => Nat.cast
        (Stage.A (q2 i))) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Abar p ^ 3 :) _ ((fun i => Nat.cast (Stage.A (q2 i)) ^ 3 : (ShelfModel.Sample → ℝ)) :) q10
        (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q21) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q25 := (Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0 (q2 q24)) :);
        (Transfer.doneBase q1 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q26 :)
      exact Transfer.doneClose _ _ q28); clear p step_rule; intro p)
  rw [Nat.card_eq_fintype_card]
  exact p.card_step

theorem bands_dyadic : ∃ k : ℕˢ, bands p = 2^k := by
  (suffices q0 : ∀ (p : Stage), ∃ (k : ℕ), (Stage.e p).d = Nat.cast (nat_lit 2) ^ k from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9
        (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => (Stage.e ρ.2).d) _ (fixed ℕ) _ q11 (@Transfer.tr_std q8 Type ℕ) :); (Transfer.doneBase q8 _ q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q13 :)
      have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q20 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q15) _ q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ (bands p) _ _ _ q17 q19 :) :); have q21 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun k => bands p = 2 ^ k : (Obj.El
        (fixed ℕ) → Prop)) :) (fun i k => (Stage.e (q2 i)).d = Nat.cast 2 ^ k :) (@Transfer.tr_std q1 Type ℕ) q20 :); have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 (q2 q22)) :); (Transfer.doneBase q1 _ q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q24 :)
      exact Transfer.doneClose _ _ q26); clear p bands_dyadic; intro p)
  obtain ⟨i,e⟩ := p.dyadic
  exact ⟨i*200,show p.n^200 = _ by rw [e,pow_mul]; simp⟩

theorem tests_dyadic : ∃ k : ℕˢ, tests p = 2^k := by
  (suffices q0 : ∀ (p : Stage), ∃ (k : ℕ), Stage.tests p = Nat.cast (nat_lit 2) ^ k from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9
        (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stage.tests ρ.2) _ (fixed ℕ) _ q11 (@Transfer.tr_std q8 Type ℕ) :); (Transfer.doneBase q8 _ q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q13 :)
      have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q20 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q15) _ q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ (tests p) _ _ _ q17 q19 :) :); have q21 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun k => tests p = 2 ^ k : (Obj.El
        (fixed ℕ) → Prop)) :) (fun i k => Stage.tests (q2 i) = Nat.cast 2 ^ k :) (@Transfer.tr_std q1 Type ℕ) q20 :); have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 (q2 q22)) :); (Transfer.doneBase q1 _ q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q24 :)
      exact Transfer.doneClose _ _ q26); clear p tests_dyadic; intro p)
  obtain ⟨i,e⟩ := p.dyadic
  exact ⟨i*500*400,by unfold Stage.tests Stage.A; rw [e,pow_mul,pow_mul]; simp⟩

variable (G : Scale) [Track p G]
theorem link : Nbar p = ((meter p G).q : ℝˢ)^128 := rate

instance : G.Small (Steps p) := ⟨inferInstance, by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    let q2 : (Hy ℝ) := hnatCast (hcard (Steps p))
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Tropic.Step.one q5
                                                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                    let q9 := Tropic.Step.two q5
                                                    have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (hnatCast (SAM.Clock.q (meter p G))) q6) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                                    let q11 : (Tropic.Basis q5) := { base := 774019, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast (SAM.Clock.q
                                                                                       (meter p G)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128) fun h => Abar p) (Tropic.fork q5 5 (fun h =>
                                                                                       Abar p ^ 3) fun h => Tropic.Step.cost q5 (hnatCast (SAM.Clock.q (meter p G)))))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Nbar p) (Tropic.fork q5 8
                                                      (fun h => Nbar p ^ 500) fun h => Scale.v G)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h => Tropic.Op.sub q5 q2 (Abar p ^ 3))
                                                      (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) fun h => Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)))) }
                                                    have q12 := Tropic.spot_intro q5 q11 2 (hnatCast (SAM.Clock.q (meter p G))) 774019 rfl rfl
                                                    have q13 := Tropic.spot_intro q5 q11 3 ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (Obj.El (fixed ℝ))) :) 774019 rfl rfl
                                                    have q14 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (Obj.El (fixed ℝ))) :)
                                                    have q15 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ q14 (Tropic.Step.cmp_z _ _ _ _ q10)
                                                    let q16 := Tropic.Mag.join q5 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                                                    have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q15) 1500
                                                    have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 774019 rfl rfl))) _ q17
                                                    have q19 := Tropic.spot_intro q5 q11 4 (Abar p) 774019 rfl rfl
                                                    have q20 := Tropic.spot_intro q5 q11 5 (Abar p ^ 3 :) 774019 rfl rfl
                                                    have q23 := Tropic.spot_intro q5 q11 11 (Tropic.Op.sub q5 q2 (Abar p ^ 3) :) 774019 rfl rfl
                                                    have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Abar p ^ 3)) :) (Tropic.Op.leSub q5 q2 (Abar p ^ 3 :)) (step_rule p)
                                                    have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                                                    have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q11 6 _ 774019 rfl rfl) q36
                                                    have q39 := Tropic.spot_intro q5 q11 7 (Nbar p) 774019 rfl rfl
                                                    have q40 := Tropic.spot_intro q5 q11 8 (Nbar p ^ 500 :) 774019 rfl rfl
                                                    have q43 := Tropic.spot_intro q5 q11 12 (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500) :) 774019 rfl rfl
                                                    have q44 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) (@A_rule p))
                                                    have q58 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 13 _ 774019 rfl rfl) _ _ q13 _ _ q39
                                                      (@Tropic.Op.subRow q5 _ _)))
                                                    have q59 := Tropic.spot_intro q5 q11 13 (Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :) 774019 rfl rfl
                                                    have q60 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)) :) (@Tropic.Op.eqSub q5 _ _) (@link p G qi1)
                                                    have q68 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 0)) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 2)) 128)
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 3)))) 1500)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 774019 4)) 3) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 774019 5)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 6))) 192000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 2)))) 192000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 774019 7)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 8)))) 3)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 5))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 774019 4)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 7)))) 1500)))))) 774019 rfl rfl
                                                    have q70 := Tropic.spot_intro q5 q11 9 (Scale.v G) 774019 rfl rfl
                                                    have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 774019 rfl rfl)
                                                    have q72 := Tropic.spot_intro q5 q11 10 (Tropic.Step.cost q5 (Scale.v G)) 774019 rfl rfl
                                                    have q73 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                                                    have q74 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                                    have q75 := Tropic.Mag.weak _ _ _ q9 _ _ q70 _ _ q72 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q5 q16)
                                                    have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q72 q73) _ q75
                                                    have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q71) _ q76
                                                    have q78 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 774019 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 10))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 9))))))) 774019 rfl rfl
                                                    have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 774019 rfl rfl) _ _ q70 q74 q8 _ q77 q78
                                                    have q81 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (Steps p))) q27 :);
                                                      (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q28 :) :); have q31 := (fun (q22 : (¬Tropic.Promo q5 true q2 (Abar p ^ 3) :)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 774019 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 11)))
                                                      (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q2 _ (@Tropic.Lin.radd q5 q11 _ _
                                                      (@Tropic.spot_intro q5 q11 11 _ 774019 rfl rfl) _ _ q20 q2 _ (Tropic.spot_intro q5 q11 1 q2 774019 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q25 :); (Tropic.Lin.finish q5 q11 true q2 true
                                                      (Tropic.Pack.spot (Nat.pow 774019 1)) (Tropic.spot_intro q5 q11 1 q2 774019 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 11))
                                                      (Tropic.Pack.spot (Nat.pow 774019 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 5)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 11))))) q26 0 (@Tropic.checked q5 q11 _ 774019 rfl rfl) q29 :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _
                                                      (Classical.byContradiction q31) :); have q34 := (fun (q21 : Tropic.Good q5 false false (Abar p)) => Tropic.Step.cmp_link _ q9 _ _ q32 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                      (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 2 rfl) q21) :); have q35 := (Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.ofPow _ _ _ _ q19 _ _ q20 _ rfl q34) :);
                                                      have q38 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.times _ _ _ _ q37 192000) :); have q49 := (fun (q47 : Tropic.Good q5 true true (Abar p)) => Tropic.Step.promo_sign _ _ _ _
                                                      (Classical.byContradiction q31) (@Iff.mpr _ _ (@Tropic.Step.pow_odd q5 _ _ 1 rfl _) q47) :); have q51 := (fun (q42 : (¬Tropic.Cmp q5 q9 (Abar p) (Nbar p ^ 500) :)) =>
                                                      have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q40 q42) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 774019 12))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ _ _ (@Tropic.Lin.radd q5 q11 _ _
                                                      (@Tropic.spot_intro q5 q11 12 _ 774019 rfl rfl) _ _ q40 _ _ q19 (@Tropic.Op.subRow q5 _ _))) _ q45 :); (Tropic.Lin.finish q5 q11 true (Abar p) true (Tropic.Pack.spot
                                                      (Nat.pow 774019 4)) q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 12)) (Tropic.Pack.spot (Nat.pow 774019 8))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 774019 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 774019 12))))) q46 0
                                                      (@Tropic.checked q5 q11 _ 774019 rfl rfl) q49 :) :); have q53 := (fun (q41 : Tropic.Good q5 false false (Nbar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q34
                                                      (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 499 rfl) q41) :); have q54 := (Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.ofPow _ _ _ _ q39 _ _ q40 _ rfl q53) :);
                                                      have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q11 q16 _ (@Tropic.Mag.weak q5 q11 q16 q9 _ _ q12 _ _ (@Tropic.spot_intro q5 q11 6 _ 774019 rfl rfl)
                                                      (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q5 q16)) 192000) _ (Tropic.Mag.times _ _ _ _ q54 3) :); have q56 := (Tropic.Mag.weak _ _ _ q9 _ _
                                                      (Tropic.spot_intro q5 q11 1 q2 774019 rfl rfl) _ _ q20 q32 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 q16) :); have q63 := (fun (q57 : (¬Tropic.Cmp q5 q9 (Nbar p)
                                                      (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :)) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 774019 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q57)
                                                      (Tropic.Pack.spot (Nat.pow 774019 13)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q59 q60) :); (Tropic.Lin.finish q5 q11 false (Nbar p) false (Tropic.Pack.spot (Nat.pow 774019 7)) q39
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 13)) (Tropic.Pack.spot (Nat.pow 774019 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 774019 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 774019 3)) (Tropic.Pack.spot (Nat.pow 774019 13)))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) 0
                                                      (@Tropic.checked q5 q11 _ 774019 rfl rfl) q53 :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ q13 (Classical.byContradiction q63) q53 (Tropic.Mag.twoMark q5 q16) :);
                                                      have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q11 q16 _ (@Tropic.Mag.weak q5 q11 q16 q9 _ _ q19 _ _ q40 (Classical.byContradiction q51) q34 (Tropic.Mag.twoMark q5 q16)) 3) _
                                                      (Tropic.Mag.times _ _ _ _ q64 1500) :); have q66 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q56 _ q65) :); have q67 := (Tropic.Mag.plus _ _ _ _
                                                      (Tropic.Mag.plus _ _ _ _ q18 _ q38) _ q66 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 774019 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q11 1 q2 774019 rfl rfl) q1 q8 _ q67 q68 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q79) :)
                                                    exact Classical.byContradiction q81)⟩

instance : G.Small (HFin (Rows p)) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1
                                                            let q2 : (Hy ℝ) := hnatCast (Rows p)
                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                            let q6 := Tropic.Step.one q5
                                                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                            let q9 := Tropic.Step.two q5
                                                            have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (hnatCast (SAM.Clock.q (meter p G))) q6) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                                            let q11 : (Tropic.Basis q5) := { base := 16512263, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast
                                                                                               (SAM.Clock.q (meter p G)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128) fun h => Abar p)
                                                                                               (Tropic.fork q5 5 (fun h => Abar p ^ 64) fun h => Tropic.Step.cost q5 (hnatCast (SAM.Clock.q (meter p G)))))) (Tropic.fork q5 9 (Tropic.fork q5 7
                                                              (fun h => Nbar p) (Tropic.fork q5 8 (fun h => Nbar p ^ 500) fun h => Scale.v G)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                              Tropic.Op.sub q5 q2 (Abar p ^ 64)) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) fun h => Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q
                                                              (meter p G)) ^ 128)))) }
                                                            have q12 := Tropic.spot_intro q5 q11 2 (hnatCast (SAM.Clock.q (meter p G))) 16512263 rfl rfl
                                                            have q13 := Tropic.spot_intro q5 q11 3 ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (Obj.El (fixed ℝ))) :) 16512263 rfl rfl
                                                            have q14 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (Obj.El (fixed ℝ))) :)
                                                            have q15 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ q14 (Tropic.Step.cmp_z _ _ _ _ q10)
                                                            let q16 := Tropic.Mag.join q5 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                                                            have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q15) 32000
                                                            have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 16512263 rfl rfl))) _ q17
                                                            have q19 := Tropic.spot_intro q5 q11 4 (Abar p) 16512263 rfl rfl
                                                            have q20 := Tropic.spot_intro q5 q11 5 (Abar p ^ 64 :) 16512263 rfl rfl
                                                            have q23 := Tropic.spot_intro q5 q11 11 (Tropic.Op.sub q5 q2 (Abar p ^ 64) :) 16512263 rfl rfl
                                                            have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@rows_rule p))
                                                            have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                                                            have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q11 6 _ 16512263 rfl rfl) q35
                                                            have q38 := Tropic.spot_intro q5 q11 7 (Nbar p) 16512263 rfl rfl
                                                            have q39 := Tropic.spot_intro q5 q11 8 (Nbar p ^ 500 :) 16512263 rfl rfl
                                                            have q42 := Tropic.Lin.ofZero _ _ false (Abar p) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 12 _ 16512263 rfl rfl) _ _ q39 _ _ q19
                                                              (@Tropic.Op.subRow q5 _ _)))
                                                            have q43 := Tropic.spot_intro q5 q11 12 (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500) :) 16512263 rfl rfl
                                                            have q44 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) :) (Tropic.Op.eqSub q5 (Abar p) (Nbar p ^ 500 :)) (A_rule p)
                                                            have q54 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 13 _ 16512263 rfl rfl) _ _ q13 _ _ q38
                                                              (@Tropic.Op.subRow q5 _ _)))
                                                            have q55 := Tropic.spot_intro q5 q11 13 (Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :) 16512263 rfl rfl
                                                            have q56 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)) :) (@Tropic.Op.eqSub q5 _ _) (@link p G qi1)
                                                            have q64 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 0))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 0)) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 16512263 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 3)))) 32000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 16512263 4)) 64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 5)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 6))) 4096000)))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 16512263 2)))) 4096000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16512263 7)) 500) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 16512263 8)))) 64)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 1))))
                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 4)))) 64) (Tropic.Pack.times
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 7)))) 32000)))))) 16512263 rfl rfl
                                                            have q66 := Tropic.spot_intro q5 q11 9 (Scale.v G) 16512263 rfl rfl
                                                            have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl)
                                                            have q68 := Tropic.spot_intro q5 q11 10 (Tropic.Step.cost q5 (Scale.v G)) 16512263 rfl rfl
                                                            have q69 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                                                            have q70 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                                            have q71 := Tropic.Mag.weak _ _ _ q9 _ _ q66 _ _ q68 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q5 q16)
                                                            have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q68 q69) _ q71
                                                            have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q67) _ q72
                                                            have q74 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 0))))
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 10))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 16512263 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 9))))))) 16512263 rfl rfl
                                                            have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl) _ _ q66 q70 q8 _ q73 q74
                                                            have q77 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (Rows p)) q27 :);
                                                              (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q28 :) :); have q31 := (fun (q22 : (¬Tropic.Cmp q5 q9 q2 (Abar p ^ 64) :)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 16512263 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 11)))
                                                              (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q2 _ (@Tropic.Lin.radd q5 q11 _ _
                                                              (@Tropic.spot_intro q5 q11 11 _ 16512263 rfl rfl) _ _ q20 q2 _ (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q25 :);
                                                              (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 16512263 1)) (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 11)) (Tropic.Pack.spot (Nat.pow 16512263 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 1)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 11))))) q26 0
                                                              (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q29 :) :); have q33 := (fun (q21 : Tropic.Good q5 false false (Abar p)) => Tropic.Step.cmp_link _ _ _ _
                                                              (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 63 rfl) q21) :);
                                                              have q34 := (Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.ofPow _ _ _ _ q19 _ _ q20 _ rfl q33) :); have q37 := (Tropic.Mag.plus _ _ _ _ q34 _
                                                              (Tropic.Mag.times _ _ _ _ q36 4096000) :); have q47 := (fun (q41 : (¬Tropic.Cmp q5 q9 (Abar p) (Nbar p ^ 500) :)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                              (Nat.pow 16512263 8)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q39 q41) (Tropic.Pack.spot (Nat.pow 16512263 12)) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q43 q44) :);
                                                              (Tropic.Lin.finish q5 q11 false (Abar p) false (Tropic.Pack.spot (Nat.pow 16512263 4)) q19 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 16512263 12)) (Tropic.Pack.spot (Nat.pow 16512263 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 16512263 8)) (Tropic.Pack.spot (Nat.pow 16512263 12)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 0 (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q33 :) :); have q49 := (fun
                                                              (q40 : Tropic.Good q5 false false (Nbar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q33 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 499 rfl) q40) :);
                                                              have q50 := (Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.ofPow _ _ _ _ q38 _ _ q39 _ rfl q49) :); have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q11 q16 _
                                                              (@Tropic.Mag.weak q5 q11 q16 q9 _ _ q12 _ _ (@Tropic.spot_intro q5 q11 6 _ 16512263 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                              (@Tropic.Mag.twoMark q5 q16)) 4096000) _ (Tropic.Mag.times _ _ _ _ q50 64) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) _ _ q20
                                                              (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 q16) :); have q59 := (fun (q53 : (¬Tropic.Cmp q5 q9 (Nbar p) (hnatCast
                                                              (SAM.Clock.q (meter p G)) ^ 128) :)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 16512263 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q53)
                                                              (Tropic.Pack.spot (Nat.pow 16512263 13)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q55 q56) :); (Tropic.Lin.finish q5 q11 false (Nbar p) false (Tropic.Pack.spot
                                                              (Nat.pow 16512263 7)) q38 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 13)) (Tropic.Pack.spot
                                                              (Nat.pow 16512263 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 3)) (Tropic.Pack.spot
                                                              (Nat.pow 16512263 13)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 0 (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q49 :) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q13
                                                              (Classical.byContradiction q59) q49 (Tropic.Mag.twoMark q5 q16) :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q11 q16 _
                                                              (@Tropic.Mag.weak q5 q11 q16 q9 _ _ q19 _ _ q39 (Classical.byContradiction q47) q33 (Tropic.Mag.twoMark q5 q16)) 64) _ (Tropic.Mag.times _ _ _ _ q60 32000) :);
                                                              have q62 := (Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q52 _ q61) :); have q63 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q37) _ q62 :);
                                                              have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) q1 q8 _ q63 q64 :);
                                                              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q75) :)
                                                            exact Classical.byContradiction q77))

instance {p : (fixed Stage)} (G : Scale) [Track p G] (f : Steps p) : G.Small (HFin (cols f)) :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        let q2 : (Hy ℝ) := hnatCast (cols f)
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                        let q9 := Tropic.Step.two q5
                        have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (hnatCast (SAM.Clock.q (meter p G))) q6) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                        let q11 : (Tropic.Basis q5) := { base := 16512263, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (SAM.Clock.q
                                                           (meter p G))) fun h => hnatCast (SAM.Clock.q (meter p G)) ^ 128)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (hnatCast (SAM.Clock.q (meter p G)))) fun h =>
                                                           Abar p) (Tropic.fork q5 6 (fun h => Abar p ^ 64) fun h => Nbar p))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Nbar p ^ 500) fun h => Scale.v G)
                          (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h => Tropic.Op.sub q5 q2 (hnatCast (Rows p)))) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => hnatCast (Rows p)) fun h => Tropic.Op.sub q5
                          (hnatCast (Rows p)) (Abar p ^ 64)) (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) fun h => Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)))) }
                        have q12 := Tropic.spot_intro q5 q11 2 (hnatCast (SAM.Clock.q (meter p G))) 16512263 rfl rfl
                        have q13 := Tropic.spot_intro q5 q11 3 ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (Obj.El (fixed ℝ))) :) 16512263 rfl rfl
                        have q14 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast (SAM.Clock.q (meter p G)) ^ 128 : (Obj.El (fixed ℝ))) :)
                        have q15 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ q14 (Tropic.Step.cmp_z _ _ _ _ q10)
                        let q16 := Tropic.Mag.join q5 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                        have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q15) 32000
                        have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 16512263 rfl rfl))) _ q17
                        have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                        have q20 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q11 4 _ 16512263 rfl rfl) q19
                        have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q20 4096000) _ (@Tropic.Mag.times q5 q11 q16 _ (@Tropic.Mag.weak q5 q11 q16 q9 _ _ q12 _ _ (@Tropic.spot_intro q5 q11 4 _ 16512263 rfl rfl)
                          (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q5 q16)) 4096000)
                        have q22 := Tropic.spot_intro q5 q11 5 (Abar p) 16512263 rfl rfl
                        have q23 := Tropic.spot_intro q5 q11 6 (Abar p ^ 64 :) 16512263 rfl rfl
                        have q26 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 11 _ 16512263 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 12 _ 16512263 rfl rfl) q2 _
                          (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 13 _ 16512263 rfl rfl) _ _ q23 _ _
                          (@Tropic.spot_intro q5 q11 12 _ 16512263 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                        have q27 := Tropic.spot_intro q5 q11 11 (Tropic.Op.sub q5 q2 (hnatCast (Rows p))) 16512263 rfl rfl
                        have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (Rows p)))) (Tropic.Op.leSub q5 q2 (hnatCast (Rows p))) (@cols_rule p f)
                        have q29 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q28)
                        have q30 := Tropic.spot_intro q5 q11 13 (Tropic.Op.sub q5 (hnatCast (Rows p)) (Abar p ^ 64) :) 16512263 rfl rfl
                        have q31 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) (@rows_rule p))
                        have q41 := Tropic.spot_intro q5 q11 7 (Nbar p) 16512263 rfl rfl
                        have q42 := Tropic.spot_intro q5 q11 8 (Nbar p ^ 500 :) 16512263 rfl rfl
                        have q45 := Tropic.Lin.ofZero _ _ false (Abar p) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 14 _ 16512263 rfl rfl) _ _ q42 _ _ q22 (@Tropic.Op.subRow q5 _ _)))
                        have q46 := Tropic.spot_intro q5 q11 14 (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500) :) 16512263 rfl rfl
                        have q47 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Abar p) (Nbar p ^ 500)) :) (Tropic.Op.eqSub q5 (Abar p) (Nbar p ^ 500 :)) (A_rule p)
                        have q57 := Tropic.Lin.ofZero _ _ false (Nbar p) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 15 _ 16512263 rfl rfl) _ _ q13 _ _ q41 (@Tropic.Op.subRow q5 _ _)))
                        have q58 := Tropic.spot_intro q5 q11 15 (Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :) 16512263 rfl rfl
                        have q59 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128)) :) (@Tropic.Op.eqSub q5 _ _) (@link p G qi1)
                        have q67 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 0)) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16512263 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 16512263 3)))) 32000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 4))) 4096000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 4))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 2)))) 4096000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16512263 5)) 64) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 16512263 6)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16512263 7)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 8)))) 64))
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 16512263 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 5)))) 64) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 16512263 7)))) 32000)))))) 16512263 rfl rfl
                        have q69 := Tropic.spot_intro q5 q11 9 (Scale.v G) 16512263 rfl rfl
                        have q70 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl)
                        have q71 := Tropic.spot_intro q5 q11 10 (Tropic.Step.cost q5 (Scale.v G)) 16512263 rfl rfl
                        have q72 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                        have q73 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                        have q74 := Tropic.Mag.weak _ _ _ q9 _ _ q69 _ _ q71 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q5 q16)
                        have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q71 q72) _ q74
                        have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q70) _ q75
                        have q77 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 16512263 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 16512263 9))))))) 16512263 rfl rfl
                        have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl) _ _ q69 q73 q8 _ q76 q77
                        have q80 := fun (q1 : ¬Scale.Mod G q2) => have q35 := (fun (q33 : Tropic.Good q5 true true q2) => have q34 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (cols f)) q33 :); (Tropic.Step.cmp_z q5
                          (Scale.v G) q2 q6 q1 q34 :) :); have q37 := (fun (q25 : (¬Tropic.Cmp q5 q9 q2 (Abar p ^ 64) :)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 6)))
                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q30 q31) :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot
                          (Nat.pow 16512263 1)) (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 11))
                          (Tropic.Pack.spot (Nat.pow 16512263 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 13)) (Tropic.Pack.spot
                          (Nat.pow 16512263 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 12))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 16512263 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 13))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q35 :) :); have q39 := (fun
                          (q24 : Tropic.Good q5 false false (Abar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Iff.mpr _ _
                          (@Tropic.Step.pow_zero_link q5 _ _ 63 rfl) q24) :); have q40 := (Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.ofPow _ _ _ _ q22 _ _ q23 _ rfl q39) :); have q50 := (fun (q44 : (¬Tropic.Cmp q5 q9 (Abar p)
                          (Nbar p ^ 500) :)) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 16512263 8)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q42 q44) (Tropic.Pack.spot (Nat.pow 16512263 14))
                          (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q46 q47) :); (Tropic.Lin.finish q5 q11 false (Abar p) false (Tropic.Pack.spot (Nat.pow 16512263 5)) q22 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 14)) (Tropic.Pack.spot (Nat.pow 16512263 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 5))))) (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 16512263 8)) (Tropic.Pack.spot (Nat.pow 16512263 14)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) 0 (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q39 :) :); have q52 := (fun (q43 : Tropic.Good q5 false false
                          (Nbar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q39 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 499 rfl) q43) :); have q53 := (Tropic.Mag.ofUnit _ _ q16 _
                          (Tropic.Mag.ofPow _ _ _ _ q41 _ _ q42 _ rfl q52) :); have q54 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.times _ _ _ _ q53 64) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) _ _ q23 (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 q16) :); have q62 := (fun (q56 : (¬Tropic.Cmp q5 q9
                          (Nbar p) (hnatCast (SAM.Clock.q (meter p G)) ^ 128) :)) => have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 16512263 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q56) (Tropic.Pack.spot
                          (Nat.pow 16512263 15)) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q58 q59) :); (Tropic.Lin.finish q5 q11 false (Nbar p) false (Tropic.Pack.spot (Nat.pow 16512263 7)) q41 (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16512263 15)) (Tropic.Pack.spot (Nat.pow 16512263 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16512263 7))))) (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 16512263 3)) (Tropic.Pack.spot (Nat.pow 16512263 15)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0 (@Tropic.checked q5 q11 _ 16512263 rfl rfl) q52 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ q13
                          (Classical.byContradiction q62) q52 (Tropic.Mag.twoMark q5 q16) :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q11 q16 _ (@Tropic.Mag.weak q5 q11 q16 q9 _ _ q22 _ _ q42
                          (Classical.byContradiction q50) q39 (Tropic.Mag.twoMark q5 q16)) 64) _ (Tropic.Mag.times _ _ _ _ q63 32000) :); have q65 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q64) :);
                          have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q21) _ q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 16512263 rfl rfl) _ _
                          (Tropic.spot_intro q5 q11 1 q2 16512263 rfl rfl) q1 q8 _ q66 q67 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q78) :)
                        exact Classical.byContradiction q80))

theorem rows_pow : Rows p = (meter p G).q ^ (4096000 : ℕ) := by
  apply hnatCast_inj (α:=ℝ) |>.mp
  rw [rows_rule,A_rule,link p G,hnatCast_pow,←pow_mul,←pow_mul]

end Track
end OAI.NumberTheory.EllipticRank.Geo
