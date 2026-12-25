-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

structure Gauge where
  /-- 0 canonical, 1 separated, 2 separated ratio -/
  shape : Fin 3
  /-- p-exponent. Positive shrinks. -/
  shift : ℤ

/-- Local lattice mode: shape and twist. -/
abbrev Mode := Hy Gauge

namespace Mode
def shape (m : Mode) : Hy (Fin 3) := Transfer.Prog.read ((_ : PUnit.{1}) × Gauge) (fun ρ => Fin 3) (fun ρ => (delta% ρ.2).shape) (Transfer.Prog.push PUnit.{1} (fun ρ => Gauge) (fixed Gauge) Transfer.Prog.empty m) (fixed (Fin 3)) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _ (fixed (Fin 3)) _ q4 (@Transfer.tr_std q1 Type (Fin 3)) :);
                                            (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q6 :)
                                          exact Transfer.doneClose _ _ q8))
def shift (m : Mode) : ℤˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (fun ρ => (delta% ρ.2).shift) (Transfer.Prog.push PUnit.{1} (fun ρ => Gauge) (fixed Gauge) Transfer.Prog.empty m) (fixed ℤ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _ (fixed ℤ) _ q4 (@Transfer.tr_std q1 Type ℤ) :); (Transfer.doneBase q1 _ q5 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q6 :)
                                  exact Transfer.doneClose _ _ q8))

def twist (m : Mode) (e : ℤˢ) : Mode := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Gauge) × ℤ) (fun ρ => Gauge) (fun ρ => { shape := (delta% (delta% ρ.1).2).shape, shift := (delta% (delta% ρ.1).2).shift + (delta% ρ.2) }) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => Gauge) (fixed Gauge) Transfer.Prog.empty m) e) (fixed Gauge) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 e q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q4 q6 q5 :);
                                               have q8 := (Transfer.Prog.fits _ (fun ρ => Gauge) (fun ρ => { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) _ (fixed Gauge) _ q7 (@Transfer.tr_std q1 Type Gauge) :);
                                               (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q11 :)
                                             exact Transfer.doneClose _ _ q13))
def canon : Mode := std ⟨0,0⟩
def sep : Mode := std ⟨1,0⟩
def ratio : Mode := std ⟨2,0⟩

def IsSep (m : Mode) := sep.shape ≤ m.shape
def IsRatio (m : Mode) := m.shape = ratio.shape

variable (m : Mode)

@[simp] theorem shape_twist (e) : (m.twist e).shape = m.shape := by (suffices q0 : ∀ (m : Gauge) (e : ℤ), { shape := m.shape, shift := m.shift + e : Gauge }.shape = m.shape from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Gauge) (q8 : Rep q6 (twist m e) q7) => have q9 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Gauge) (fixed Gauge) _ (twist m e) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _
                                                                          (fixed (Fin 3)) _ q9 (@Transfer.tr_std q6 Type (Fin 3)) :); (Transfer.doneBase q6 _ q10 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Gauge) q11 :)
                                                                        have q26 := fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → Gauge) (q16 : Rep q14 m q15) => have q19 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Gauge) (fixed Gauge) _ m _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → ℤ) (q18 : Rep q14 e q17) =>
                                                                          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Gauge) (fun ρ =>
                                                                          { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) _ (fixed Gauge) _ q20 (@Transfer.tr_std q14 Type Gauge) :); (Transfer.doneBase q14 _ q21 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℤ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Gauge) q24 :)
                                                                        have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Gauge) (q32 : Rep q30 m q31) => have q33 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Gauge) (fixed Gauge) _ m _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _ (fixed
                                                                          (Fin 3)) _ q33 (@Transfer.tr_std q30 Type (Fin 3)) :); (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Gauge) q35 :)
                                                                        have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) => have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Gauge) (fixed Gauge) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q38 :);
                                                                          have q44 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 e q4) => have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _
                                                                          (@Transfer.Prog.models_push q1 _ _ _ _ e _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ m _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
                                                                          have q28 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ (twist m e) _ (fun i => { shape := (q2 i).shape, shift := (q2 i).shift + q4 i })
                                                                          (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q28 :); have q40 := (Transfer.tr_eq _ _ (shape
                                                                          (twist m e)) (shape m) _ _ q29 q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 (q2 q41) (q4 q41) :); (Transfer.doneBase q1 _
                                                                          (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q44 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q46 :)
                                                                        exact Transfer.doneClose _ _ q48); clear m shape_twist e; intro m e); rfl
@[simp] theorem shift_twist (e) : (m.twist e).shift = m.shift + e := by (suffices q0 : ∀ (m : Gauge) (e : ℤ), { shape := m.shape, shift := m.shift + e : Gauge }.shift = m.shift + e from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Gauge) (q8 : Rep q6 (twist m e) q7) => have q9 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Gauge) (fixed Gauge) _ (twist m e) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _
                                                                              (fixed ℤ) _ q9 (@Transfer.tr_std q6 Type ℤ) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Gauge) q11 :)
                                                                            have q26 := fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → Gauge) (q16 : Rep q14 m q15) => have q19 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Gauge) (fixed Gauge) _ m _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → ℤ) (q18 : Rep q14 e q17) =>
                                                                              have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Gauge) (fun ρ =>
                                                                              { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) _ (fixed Gauge) _ q20 (@Transfer.tr_std q14 Type Gauge) :); (Transfer.doneBase q14 _ q21 :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℤ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Gauge) q24 :)
                                                                            have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Gauge) (q32 : Rep q30 m q31) => have q33 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Gauge) (fixed Gauge) _ m _ q31 (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _
                                                                              (fixed ℤ) _ q33 (@Transfer.tr_std q30 Type ℤ) :); (Transfer.doneBase q30 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Gauge) q35 :)
                                                                            have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) => have q38 := (Transfer.Prog.models_push _
                                                                              (fun ρ => Gauge) (fixed Gauge) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (Transfer.doneClose _ _ q37) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (shift m) _ (fun i => (q2 i).shift)
                                                                              (@Transfer.Prog.models_empty q1) q39 :); have q47 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 e q4) => have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (Transfer.doneClose _ _ q26) _ (@Transfer.Prog.models_push q1 _ _ _ _ e _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ m _ q2
                                                                              (@Transfer.Prog.models_empty q1) q3) q5) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ (twist m e) _ (fun i =>
                                                                              { shape := (q2 i).shape, shift := (q2 i).shift + q4 i }) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (Transfer.doneClose _ _ q13) _ q28 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q4 q40 q5 :);
                                                                              have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd (shift m) e) _ q41 :); have q43 := (Transfer.tr_eq _ _ (shift
                                                                              (twist m e)) _ _ _ q29 q42 :); have q45 := (fun (q44 : ShelfModel.Sample) => q0 (q2 q44) (q4 q44) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q43 q45) :) :);
                                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q49 :)
                                                                            exact Transfer.doneClose _ _ q51); clear m shift_twist e; intro m e); rfl

@[simp] theorem shift_canon : canon.shift = 0 := by (suffices q0 : @Eq ℤ (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 0))) 0)) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 canon q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                          (fixed Gauge) _ canon _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _ (fixed ℤ) _ q4
                                                          (@Transfer.tr_std q1 Type ℤ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q6 :)
                                                        have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                        have q10 := @Nat.instNeZeroSucc 2
                                                        have q11 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)
                                                        have q12 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) q9 q11
                                                        have q13 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q12
                                                        have q14 := Transfer.tr_eq _ _ (shift canon) _ _ _ q13 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                                        exact Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0))); rfl
@[simp] theorem shift_sep : sep.shift = 0 := by (suffices q0 : @Eq ℤ (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 1))) 0)) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 sep q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                      (fixed Gauge) _ sep _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _ (fixed ℤ) _ q4 (@Transfer.tr_std q1 Type ℤ) :);
                                                      (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q6 :)
                                                    have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                    have q10 := @Nat.instNeZeroSucc 2
                                                    have q11 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0)
                                                    have q12 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ sep _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) _) 0) q9 q11
                                                    have q13 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q12
                                                    have q14 := Transfer.tr_eq _ _ (shift sep) _ _ _ q13 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                                    exact Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0))); rfl
@[simp] theorem shift_ratio : ratio.shift = 0 := by (suffices q0 : @Eq ℤ (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 2))) 0)) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 ratio q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                          (fixed Gauge) _ ratio _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _ (fixed ℤ) _ q4
                                                          (@Transfer.tr_std q1 Type ℤ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q6 :)
                                                        have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                        have q10 := @Nat.instNeZeroSucc 2
                                                        have q11 := @Transfer.tr_std ShelfModel.Stage.first Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0)
                                                        have q12 := Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ ratio _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0) q9 q11
                                                        have q13 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q12
                                                        have q14 := Transfer.tr_eq _ _ (shift ratio) _ _ _ q13 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                                        exact Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0))); rfl

theorem shape_min : canon.shape ≤ m.shape := by (suffices q0 : ∀ (x2 : Gauge), @LE.le (Fin 3) _ (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 0))) 0)) x2.shape from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Gauge) (q6 : Rep q4 canon q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                      (fixed Gauge) _ canon _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _ (fixed (Fin 3)) _ q7 (@Transfer.tr_std q4 Type
                                                      (Fin 3)) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Gauge) q9 :)
                                                    have q12 := @Nat.instNeZeroSucc 2
                                                    have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Gauge) (q19 : Rep q17 m q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                      (fixed Gauge) _ m _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _ (fixed (Fin 3)) _ q20
                                                      (@Transfer.tr_std q17 Type (Fin 3)) :); (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Gauge) q22 :)
                                                    have q33 := fun (q1 : ShelfModel.Stage) => have q13 := (@Transfer.tr_std q1 Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Gauge) (fixed Gauge) _ canon _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) (@Transfer.Prog.models_empty q1) q13 :);
                                                      have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin 3) (fixed (Fin 3)) _ (shape canon) _ (fun
                                                      (i : ShelfModel.Sample) => @Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0)) (@Transfer.Prog.models_empty q1) q15 :); have q31 := (fun (q2 : ShelfModel.Sample → Gauge)
                                                      (q3 : Rep q1 m q2) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                      have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Fin 3) (fixed (Fin 3)) _ (shape m) _ (fun i =>
                                                      (q2 i).shape) q16 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q30 := (Transfer.finish _ _ q28 (fun (q29 : ShelfModel.Sample) => q0
                                                      (q2 q29)) :); (Transfer.doneBase q1 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q31 :)
                                                    exact Transfer.doneClose _ _ q33); clear m shape_min; intro m); exact Fin.zero_le _
theorem shape_max : m.shape ≤ ratio.shape := by (suffices q0 : ∀ (x2 : Gauge), @LE.le (Fin 3) _ x2.shape (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 2))) 0)) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Gauge) (q6 : Rep q4 m q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                      (fixed Gauge) _ m _ q5 (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _ (fixed (Fin 3)) _ q7 (@Transfer.tr_std q4 Type
                                                      (Fin 3)) :); (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Gauge) q9 :)
                                                    have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Gauge) (q17 : Rep q15 ratio q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                      (fixed Gauge) _ ratio _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _ (fixed (Fin 3)) _ q18
                                                      (@Transfer.tr_std q15 Type (Fin 3)) :); (Transfer.doneBase q15 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Gauge) q20 :)
                                                    have q23 := @Nat.instNeZeroSucc 2
                                                    have q33 := fun (q1 : ShelfModel.Stage) => have q24 := (@Transfer.tr_std q1 Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Gauge) (fixed Gauge) _ ratio _ (fun (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0) (@Transfer.Prog.models_empty q1) q24 :);
                                                      have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q25 :); have q31 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) =>
                                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin 3) (fixed (Fin 3)) _ (shape m) _ (fun i => (q2 i).shape)
                                                      (@Transfer.Prog.models_empty q1) q13 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Fin 3) (fixed (Fin 3)) _ (shape ratio) _ (fun (i : ShelfModel.Sample) => @Gauge.shape
                                                      (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) _) 0)) q14 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q30 := (Transfer.finish _ _ q28 (fun
                                                      (q29 : ShelfModel.Sample) => q0 (q2 q29)) :); (Transfer.doneBase q1 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q31 :)
                                                    exact Transfer.doneClose _ _ q33); clear m shape_max; intro m); exact Fin.le_last _

theorem ext {m n : Mode} (h : m.shape = n.shape) (e : m.shift = n.shift) : m = n := by
  (suffices q0 : ∀ {m n : Gauge}, m.shape = n.shape → m.shift = n.shift → m = n from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Gauge) (q8 : Rep q6 m q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q7 (@Transfer.Prog.models_empty q6) q8 :);
        have q10 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _ (fixed (Fin 3)) _ q9 (@Transfer.tr_std q6 Type (Fin 3)) :); (Transfer.doneBase q6 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Gauge) q11 :)
      have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → Gauge) (q18 : Rep q16 n q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ n _ q17
        (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => Fin 3) (fun ρ => ρ.2.shape) _ (fixed (Fin 3)) _ q19 (@Transfer.tr_std q16 Type (Fin 3)) :); (Transfer.doneBase q16 _ q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Gauge) q21 :)
      have q36 := fun (q29 : ShelfModel.Stage) => have q34 := (fun (q30 : ShelfModel.Sample → Gauge) (q31 : Rep q29 m q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q30
        (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _ (fixed ℤ) _ q32 (@Transfer.tr_std q29 Type ℤ) :); (Transfer.doneBase q29 _ q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type Gauge) q34 :)
      have q46 := fun (q39 : ShelfModel.Stage) => have q44 := (fun (q40 : ShelfModel.Sample → Gauge) (q41 : Rep q39 n q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ n _ q40
        (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _ (fixed ℤ) _ q42 (@Transfer.tr_std q39 Type ℤ) :); (Transfer.doneBase q39 _ q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Gauge) q44 :)
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q58 := (fun (q4 : ShelfModel.Sample → Gauge) (q5 : Rep q1 n q4) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :);
        have q26 := (Transfer.tr_eq _ _ (shape m) (shape n) _ _ q15 q25 :); have q57 := (fun (q27 : Reidx q1) (q28 : ∀ (i : ShelfModel.Sample), (q2 (q27.run i)).shape = (q4 (q27.run i)).shape) => have q37 := (Transfer.Prog.models_push _
        (fun ρ => Gauge) (fixed Gauge) _ m _ (fun i => q2 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q37 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ n _ (fun i => q4 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q5 q27) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q46) _ q47 :); have q49 := (Transfer.tr_eq _ _ (shift m) (shift n) _ _ q38 q48 :); have q56 := (fun (q50 : Reidx q27.stage) (q51 : ∀ (i : ShelfModel.Sample), (q2 (q27.run (q50.run i))).shift = (q4 (q27.run
        (q50.run i))).shift) => have q52 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q27) q50) (Rep.reidx (Rep.reidx q5 q27) q50) :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 (q28 (q50.run q53)) (q51 q53) :);
        (Transfer.doneBase q50.stage _ (Transfer.finish _ _ q52 q54) :) :); (Transfer.dischargeProof _ _ _ e _ q49 q56 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Gauge) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q60 :)
      exact Transfer.doneClose _ _ q62); clear m n h e; intro m n h e); cases m; cases n; simp_all

@[simp] theorem twist_zero : m.twist 0 = m := by apply Mode.ext <;> simp

theorem twist_add (e e') : m.twist (e+e') = (m.twist e).twist e' := by
  apply Mode.ext <;> simp [add_assoc]

theorem by_cases {P : Mode → Prop}
    (hc : ∀ e, P (canon.twist e)) (hs : ∀ e, P (sep.twist e))
    (hr : ∀ e, P (ratio.twist e)) (m) : P m := by
  have h : m = canon.twist m.shift ∨ m = sep.twist m.shift ∨ m = ratio.twist m.shift := by
    (suffices q0 : ∀ (x6 : Gauge), @Or (@Eq Gauge x6 (@Gauge.mk (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 0))) 0)) (@HAdd.hAdd ℤ ℤ ℤ _ (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3)
       (nat_lit 0) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 0))) 0)) x6.shift))) (@Or (@Eq Gauge x6 (@Gauge.mk (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 1))) 0))
       (@HAdd.hAdd ℤ ℤ ℤ _ (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 1))) 0)) x6.shift))) (@Eq Gauge x6 (@Gauge.mk (@Gauge.shape (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2)
       (@Fin.instOfNat 3 canon._proof_1 (nat_lit 2))) 0)) (@HAdd.hAdd ℤ ℤ ℤ _ (@Gauge.shift (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat 3 canon._proof_1 (nat_lit 2))) 0)) x6.shift)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Gauge
        have q17 := fun (q5 : ShelfModel.Stage) => have q15 := (fun (q6 : ShelfModel.Sample → Gauge) (q7 : Rep q5 canon q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Gauge) q4 _ canon _ q6 (@Transfer.Prog.models_empty q5) q7 :);
          have q13 := (fun (q8 : ShelfModel.Sample → ℤ) (q9 : Rep q5 (shift m) q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (shift m) _ q8 q10 q9 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Gauge) (fun ρ =>
          { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) _ q4 _ q11 (@Transfer.tr_std q5 Type Gauge) :); (Transfer.doneBase q5 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℤ) q13 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Gauge) q15 :)
        have q18 := @Nat.instNeZeroSucc 2
        have q28 := fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → Gauge) (q23 : Rep q21 m q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Gauge) q4 _ m _ q22 (@Transfer.Prog.models_empty q21) q23 :);
          have q25 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ρ.2.shift) _ (fixed ℤ) _ q24 (@Transfer.tr_std q21 Type ℤ) :); (Transfer.doneBase q21 _ q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Gauge) q26 :)
        have q46 := fun (q34 : ShelfModel.Stage) => have q44 := (fun (q35 : ShelfModel.Sample → Gauge) (q36 : Rep q34 sep q35) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Gauge) q4 _ sep _ q35
          (@Transfer.Prog.models_empty q34) q36 :); have q42 := (fun (q37 : ShelfModel.Sample → ℤ) (q38 : Rep q34 (shift m) q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (shift m) _ q37 q39 q38 :);
          have q41 := (Transfer.Prog.fits _ (fun ρ => Gauge) (fun ρ => { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) _ q4 _ q40 (@Transfer.tr_std q34 Type Gauge) :); (Transfer.doneBase q34 _ q41 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℤ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type Gauge) q44 :)
        have q61 := fun (q49 : ShelfModel.Stage) => have q59 := (fun (q50 : ShelfModel.Sample → Gauge) (q51 : Rep q49 ratio q50) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Gauge) q4 _ ratio _ q50
          (@Transfer.Prog.models_empty q49) q51 :); have q57 := (fun (q52 : ShelfModel.Sample → ℤ) (q53 : Rep q49 (shift m) q52) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (shift m) _ q52 q54 q53 :);
          have q56 := (Transfer.Prog.fits _ (fun ρ => Gauge) (fun ρ => { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) _ q4 _ q55 (@Transfer.tr_std q49 Type Gauge) :); (Transfer.doneBase q49 _ q56 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 Type ℤ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 Type Gauge) q59 :)
        have q69 := fun (q1 : ShelfModel.Stage) => have q19 := (@Transfer.tr_std q1 Gauge (@Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Gauge) q4 _ canon _ (fun
          (i : ShelfModel.Sample) => @Gauge.mk (@OfNat.ofNat (Fin 3) (nat_lit 0) _) 0) (@Transfer.Prog.models_empty q1) q19 :); have q67 := (fun (q2 : ShelfModel.Sample → Gauge) (q3 : Rep q1 m q2) => have q29 := (Transfer.Prog.models_push _
          (fun ρ => Gauge) q4 _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
          (shift m) _ (fun i => (q2 i).shift) q20 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q31 :); have q33 := (Transfer.tr_eq _ _ _ (twist canon (shift m)) _ _ q3 q32 :);
          have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q1)
          (@Transfer.tr_std q1 _ _)) q30) :); have q48 := (Transfer.tr_eq _ _ _ (twist sep (shift m)) _ _ q3 q47 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _)) q30) :); have q63 := (Transfer.tr_eq _ _ _ (twist ratio (shift m)) _ _ q3 q62 :);
          have q64 := (Transfer.tr_or _ _ _ _ q33 (Transfer.tr_or _ _ _ _ q48 q63) :); have q66 := (Transfer.finish _ _ q64 (fun (q65 : ShelfModel.Sample) => q0 (q2 q65)) :); (Transfer.doneBase q1 _ q66 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q67 :)
        exact Transfer.doneClose _ _ q69); clear m; intro m)
    obtain ⟨i,s⟩ := m
    fin_cases i <;> simp
  rcases h with h|h|h
  · exact h.symm ▸ hc _
  · exact h.symm ▸ hs _
  · exact h.symm ▸ hr _

end Mode

namespace Params
variable (z : Params)

/-- Normalized exponent. -/
def load (e : ℤˢ) : ℝˢ := e / (z.n : ℝˢ)

/-- Moderate normalized twist. -/
def Valid (m : Mode) := z.d.Mod (z.load m.shift)

@[simp] theorem load_zero : z.load 0 = 0 := by (suffices q0 : ∀ (capture : ℕ), @Eq ℝ (@HDiv.hDiv ℝ ℝ ℝ _ (@Int.cast ℝ _ (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) (Nat.cast capture)) 0 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   let q4 := z.n
                                                   have q5 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast 0) (hnatCast q4)
                                                   have q17 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :);
                                                     have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast 0) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast 0) _ (fun i =>
                                                     Int.cast 0) (@Transfer.Prog.models_empty q1) q7 :); have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :);
                                                     have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q2 i)) q8 q10 :); have q12 := (Transfer.tr_eq _ _ (load z 0) _ _ _
                                                     (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q11) (@Transfer.tr_std q1 ℝ 0) :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :);
                                                     (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                                   exact Transfer.doneClose _ _ q17); intro capture); simp
theorem load_add (e e') : z.load (e+e') = z.load e + z.load e' := by (suffices q0 : ∀ (e e' : ℤ) (capture : ℕ), HDiv.hDiv (α := ℝ) (Int.cast (e + e')) (Nat.cast capture) = HDiv.hDiv (α := ℝ) (Int.cast e) (Nat.cast capture) + HDiv.hDiv
                                                                        (α := ℝ) (Int.cast e') (Nat.cast capture) from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q8 : (Hy ℝ) := hnatCast z.n
                                                                         have q9 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (e + e')) q8
                                                                         let q15 := fixed ℝ
                                                                         have q20 := @instAddHy._proof_1 ℝ Real.instAdd (load z e) (load z e')
                                                                         have q21 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast e) q8
                                                                         have q26 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast e') q8
                                                                         have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                                           (fixed ℤ) _ e _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast e) _ q10 :);
                                                                           have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (hintCast e) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q22 :); have q38 := (fun
                                                                           (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 e' q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e' _ q4 q10 q5 :);
                                                                           have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd e e') _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                                                           (e + e') _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast
                                                                           (e + e')) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (hintCast (e + e')) _ (fun i => Int.cast (q2 i + q4 i))
                                                                           (@Transfer.Prog.models_empty q1) q14 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e' _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                           have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast e') _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _
                                                                           (hintCast e') _ (fun i => Int.cast (q4 i)) (@Transfer.Prog.models_empty q1) q28 :); have q36 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) =>
                                                                           have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q8 _ (fun i => Nat.cast (q6 i)) q16 q18 :);
                                                                           have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q8 _ (fun i => Nat.cast (q6 i)) q23 q18 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _
                                                                           (load z e) _ (fun i => Int.cast (q2 i) / Nat.cast (q6 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q24) :);
                                                                           have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q8 _ (fun i => Nat.cast (q6 i)) q29 q18 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _
                                                                           (load z e') _ (fun i => Int.cast (q4 i) / Nat.cast (q6 i)) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q30) :); have q32 := (Transfer.tr_eq _ _ (load z
                                                                           (e + e')) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q19) (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q31) :); have q34 := (fun (q33 : ShelfModel.Sample) => q0
                                                                           (q2 q33) (q4 q33) (q6 q33) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q1 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q38 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q40 :)
                                                                         exact Transfer.doneClose _ _ q42); clear e e'; intro e e' capture); simp [add_div]

theorem fare_eq (p : HPrime) (e : ℤˢ) : z.fare p e = z.load e * p.log := by
  unfold fare load
  ring

theorem cast_shift_twist (m : Mode) (e : ℤˢ) :
    ((m.twist e).shift : ℝˢ) = (m.shift : ℝˢ) + (e : ℝˢ) := by simp [hintCast_add]
theorem cast_shift_canon : (Mode.canon.shift : ℝˢ) = 0 := by simp
theorem cast_shift_sep : (Mode.sep.shift : ℝˢ) = 0 := by simp
theorem cast_shift_ratio : (Mode.ratio.shift : ℝˢ) = 0 := by simp

theorem valid_canon : z.Valid .canon := by (set_option backward.isDefEq.respectTransparency false in
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            have q6 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v (d z)) (hintCast (Mode.shift Mode.canon) / hnatCast z.n) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 (@Tropic.Step.prod_left q4 _ _ _
                                              (@Tropic.Op.divRow q4 _ _) cast_shift_canon)
                                            have q7 := fun (q1 : ¬Valid z Mode.canon) => q1 (Classical.byContradiction q6)
                                            exact Classical.byContradiction q7)
theorem valid_sep : z.Valid .sep := by (set_option backward.isDefEq.respectTransparency false in
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        have q6 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v (d z)) (hintCast (Mode.shift Mode.sep) / hnatCast z.n) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 (@Tropic.Step.prod_left q4 _ _ _
                                          (@Tropic.Op.divRow q4 _ _) cast_shift_sep)
                                        have q7 := fun (q1 : ¬Valid z Mode.sep) => q1 (Classical.byContradiction q6)
                                        exact Classical.byContradiction q7)
theorem valid_ratio : z.Valid .ratio := by (set_option backward.isDefEq.respectTransparency false in
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            have q6 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v (d z)) (hintCast (Mode.shift Mode.ratio) / hnatCast z.n) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 (@Tropic.Step.prod_left q4 _ _ _
                                              (@Tropic.Op.divRow q4 _ _) cast_shift_ratio)
                                            have q7 := fun (q1 : ¬Valid z Mode.ratio) => q1 (Classical.byContradiction q6)
                                            exact Classical.byContradiction q7)

theorem Valid.twist {z} {m : Mode} {e} (hm : Valid z m) (he : z.d.Mod (z.load e)) :
    z.Valid (m.twist e) := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               let q4 := Tropic.Step.two q3
                               let q5 := Tropic.Step.one q3
                               have q6 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                               have q7 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q6)
                               let q8 : (Hy ℝ) := hnatCast z.n
                               let q10 : (Hy ℝ) := hintCast (Mode.shift (Mode.twist m e))
                               let q11 : (Hy ℝ) := hintCast (Mode.shift m)
                               have q12 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 6 q11 13 rfl rfl
                               have q13 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 4 (hintCast e) 13 rfl rfl
                               have q14 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 7 (q11 + hintCast e) 13 rfl rfl
                               have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Obj.El (fixed ℝ)) (q11 + hintCast e))
                               have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 8 _ 13 rfl rfl) _ _ q14 q10 _ (@Tropic.spot_intro q3 _ 2 q10 13 rfl rfl) (@Tropic.Op.subRow q3 q10 _))
                               have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                               have q23 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.sharp) q8 (hnatCast z.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                               have q25 := fun (q22 : Tropic.Good q3 false false (Tropic.Op.inv q3 q8)) => have q24 := (Iff.mp (@Tropic.Step.inv_good q3 q8 _ rfl _ _) q22 :); (Tropic.Step.cmp_z _ _ _ _ q23 q24 :)
                               have q29 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 2 q10 13 rfl rfl
                               have q30 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 3 (Tropic.Op.inv q3 q8) 13 rfl rfl
                               have q31 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 1 (q10 / q8) 13 rfl rfl
                               have q35 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 9 (q11 / q8) 13 rfl rfl
                               have q36 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 0 q5 13 rfl rfl
                               have q40 := Tropic.checked q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                  Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))))
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                               have q44 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 8 (Tropic.Op.sub q3 q10 (q11 + hintCast e)) 13 rfl rfl
                               have q45 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 q10 (q11 + hintCast e))) (Tropic.Op.eqSub q3 q10 (q11 + hintCast e)) (cast_shift_twist m e)
                               have q51 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                     Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) 5 (hintCast e / q8) 13 rfl rfl
                               have q55 := Tropic.checked q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                  Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                               have q57 := fun (q1 : ¬Valid z (Mode.twist m e)) => have q21 := (fun (q19 : Tropic.Good q3 false false q10) => Tropic.Step.cmp_z q3 (Scale.v (d z)) (q10 / q8) q5 q1 (@Tropic.Step.prod_left q3 q10 _ _
                                 (@Tropic.Op.divRow q3 q10 q8) q19) :); have q32 := (Tropic.Step.cmp_z q3 (Scale.v (d z)) (q10 / q8) q5 q1 :); have q33 := (Tropic.Mag.ofMul _ _ _ _ q29 _ _ q30 _ _ q31 (Tropic.Op.divRow q3 q10 q8) q32 :);
                                 have q34 := (Tropic.Mag.ofUnit q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                        Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) (Scale.v (d z)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                 (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) q33 :); have q42 := (fun (q18 : Tropic.Cmp q3 q4 q10 q11) => have q26 := (Tropic.Step.prod_nz q3 q11 (Tropic.Op.inv q3 q8) (q11 / q8)
                                 (Tropic.Op.divRow q3 q11 q8) (Tropic.Step.cmp_link _ _ _ _ q18 q21) q25 :); have q27 := (Tropic.Mag.ofMul _ _ _ _ q12 _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 9 _ 13 rfl rfl)
                                 (Tropic.Op.divRow q3 q11 q8) q26 :); have q28 := (Tropic.Mag.ofUnit _ _ (Scale.v (d z)) _ (Tropic.Mag.negUnit _ _ _ q27) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q36 hm q26
                                 (Tropic.Mag.rootMark q3 (Scale.v (d z))) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q12 q18 q21 (Tropic.Mag.twoMark q3 (Scale.v (d z))) :); have q39 := (Tropic.Mag.plus _ _ _ _
                                 (Tropic.Mag.plus _ _ _ _ q34 _ q28) _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q31 q1 q7 _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :) :);
                                 have q43 := (Tropic.Lin.plus q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h =>
                                                                      Tropic.Op.inv q3 q8) fun h => hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e)
                                 (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10 (q11 + hintCast e)) fun h => q11 / q8))) }) false q10 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8))
                                 (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Lin.ofZero _ _ false q10 _ q17) (Tropic.Pack.spot (Nat.pow 13 6))
                                 (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q42) :); have q48 := (fun (q9 : ¬Tropic.Cmp q3 q4 q10 (hintCast e)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4))
                                 (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q9) (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q44 q45) :); (Tropic.Lin.finish q3
                                 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q10 / q8) (Tropic.fork q3 2 (fun h => q10) (Tropic.fork q3 3 (fun h => Tropic.Op.inv q3 q8) fun h =>
                                      hintCast e))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => hintCast e / q8) fun h => q11) (Tropic.fork q3 7 (fun h => q11 + hintCast e) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q10
                                 (q11 + hintCast e)) fun h => q11 / q8))) }) false q10 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q3 _ 2 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.spot (Nat.pow 13 6)))
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 0 (@Tropic.checked q3 _ _ 13 rfl rfl) q21 :) :);
                                 have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q21 :); have q50 := (Tropic.Step.prod_nz _ (hintCast e) _ (hintCast e / q8) (Tropic.Op.divRow q3 (hintCast e) q8) q49 q25 :);
                                 have q52 := (Tropic.Mag.ofMul _ _ _ _ q13 _ _ q30 _ _ q51 (Tropic.Op.divRow q3 (hintCast e) q8) q50 :); have q53 := (Tropic.Mag.ofUnit _ _ (Scale.v (d z)) _ (Tropic.Mag.negUnit _ _ _ q52) :);
                                 have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q53) _ (@Tropic.Mag.plus q3 _ _ _ (@Tropic.Mag.weak q3 _ _ _ _ _ q51 q5 _ q36 he q50 (Tropic.Mag.rootMark q3 (Scale.v (d z)))) _
                                 (@Tropic.Mag.weak q3 _ _ q4 q10 _ q29 _ _ q13 (Classical.byContradiction q48) q21 (Tropic.Mag.twoMark q3 (Scale.v (d z))))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q31 q1 q7 _ q54 q55 :);
                                 (Tropic.Mag.finish _ _ q56 :)
                               exact Classical.byContradiction q57)

end Params
end OAI.NumberTheory.RankCircuits.Square
