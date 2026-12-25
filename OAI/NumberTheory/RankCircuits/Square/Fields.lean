-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Square.RowPrice
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA
open scoped NumberField

/-- Arithmetic passes in this bundle when abstracting over
internal number fields. Most other ordinary-stage APIs can stick
to unbundled `{K} [Field K] [NumberField K] ...`. -/
structure StationField where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  [gal : IsGalois ℚ K]

attribute [instance] StationField.field StationField.nf StationField.gal

abbrev NF := Hy StationField
abbrev HPri := Hy Nat.Primes

namespace NF
variable (k : NF)

def K : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k)
def O : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × StationField) (fun ρ => 𝓞 (delta% ρ.2).K) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k)
def mat (I J : Obj) : Obj := Transfer.Prog.readType ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k)
def Gal : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × StationField) (fun ρ => Gal((delta% ρ.2).K/ℚ)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k)
def arch : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × StationField) (fun ρ => Arch (delta% ρ.2).K) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k)
def fin (p : HPri) : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes)
  (fixed Nat.Primes) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) p)

instance : HFinite k.Gal := by (suffices q0 : ∀ (k : StationField), Finite Gal(k.K/ℚ) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                     (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                     (GermKit.U.standard Type) _ (Gal k) _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :);
                                     have q9 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Gal k)) _ q7) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q10 :)
                                   exact Transfer.doneClose _ _ q12); clear k instHFiniteGal; intro k); infer_instance
instance : Nonempty k.Gal := by (suffices q0 : ∀ (k : StationField), Nonempty Gal(k.K/ℚ) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q4 := (Transfer.tr_nonempty (Gal k) _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q6 := (Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0 (q2 q5)) :);
                                      (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q7 :)
                                    exact Transfer.doneClose _ _ q9); clear k instNonemptyElGal; intro k); infer_instance
instance : HFinite k.arch := by (suffices q0 : ∀ (k : StationField), Finite (Arch k.K) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                      (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Arch ρ.2.K) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ (arch k) _ (fun i => Arch (q2 i).K) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q6 :);
                                      have q9 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (arch k)) _ q7) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q10 :)
                                    exact Transfer.doneClose _ _ q12); clear k instHFiniteArch; intro k); infer_instance
instance (p : HPri) : HFinite (k.fin p) := by (suffices q0 : ∀ (k : StationField) (p : Nat.Primes), Finite (FinEmb k.K p) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                    (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q7 := (Transfer.Prog.models_push _
                                                    (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) (GermKit.U.standard Type) _ (fin k p) _ (fun i => FinEmb (q2 i).K (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                    Finite ρ.2) _ _ q9 :); have q12 := (fun (q11 : ShelfModel.Sample) => q0 (q2 q11) (q4 q11) :); have q13 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (fin k p)) _ q10) q12 :);
                                                    (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q14 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q16 :)
                                                  exact Transfer.doneClose _ _ q18); clear k instHFiniteFin p; intro k p); infer_instance

instance : Zero k.K := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) (K k) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                               (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × StationField)
                               (fun ρ => ρ.2.K) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) (K k) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q7 :)
                             exact Transfer.doneClose _ _ q9)))⟩
instance : One k.K := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (fun ρ => 1) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) (K k) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                              (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × StationField)
                              (fun ρ => ρ.2.K) (fun ρ => 1) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) (K k) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q7 :)
                            exact Transfer.doneClose _ _ q9)))⟩
instance : Add k.K := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) × (delta% (delta% ρ.1).2).K) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) + (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) (fun ρ => (delta% (delta% ρ.1).2).K) (K k) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (K k)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) y) (K k) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                         (q4.run i)).K) (q6 : Rep q4.stage x q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → (q2 (q4.run (q7.run i))).K) (q9 : Rep q7.stage y q8) =>
                                         have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                         (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (K k) _ x _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ρ.1.2.K) (K k) _ y _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage
                                         ((ρ : (ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) × ρ.1.2.K) (fun ρ => ρ.1.1.2.K) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) (fun ρ => ρ.1.2.K) (K k)
                                         (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (K k) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) y) (K k) (fun i =>
                                         ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (K k) _ _
                                         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q19 :)
                                       exact Transfer.doneClose _ _ q21))⟩
instance : Sub k.K := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) × (delta% (delta% ρ.1).2).K) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) - (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) (fun ρ => (delta% (delta% ρ.1).2).K) (K k) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (K k)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) y) (K k) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                         (q4.run i)).K) (q6 : Rep q4.stage x q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → (q2 (q4.run (q7.run i))).K) (q9 : Rep q7.stage y q8) =>
                                         have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                         (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (K k) _ x _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ρ.1.2.K) (K k) _ y _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage
                                         ((ρ : (ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) × ρ.1.2.K) (fun ρ => ρ.1.1.2.K) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) (fun ρ => ρ.1.2.K) (K k)
                                         (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (K k) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) y) (K k) (fun i =>
                                         ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (K k) _ _
                                         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q19 :)
                                       exact Transfer.doneClose _ _ q21))⟩
instance : Neg k.K := ⟨fun x => Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) (fun ρ => (delta% (delta% ρ.1).2).K) (fun ρ => -(delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
  (delta% ρ.2).K) (K k) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) (K k) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                       (q4.run i)).K) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                       (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (K k) _ x _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q7 :);
                                       have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) (fun ρ => ρ.1.2.K) (fun ρ => -ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (K k)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) (K k) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                                       (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2
                                       (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q13 :)
                                     exact Transfer.doneClose _ _ q15))⟩
instance : Mul k.K := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) × (delta% (delta% ρ.1).2).K) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) * (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) (fun ρ => (delta% (delta% ρ.1).2).K) (K k) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (K k)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) y) (K k) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                         (q4.run i)).K) (q6 : Rep q4.stage x q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → (q2 (q4.run (q7.run i))).K) (q9 : Rep q7.stage y q8) =>
                                         have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                         (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (K k) _ x _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ρ.1.2.K) (K k) _ y _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage
                                         ((ρ : (ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) × ρ.1.2.K) (fun ρ => ρ.1.1.2.K) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) (fun ρ => ρ.1.2.K) (K k)
                                         (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (K k) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) y) (K k) (fun i =>
                                         ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (K k) _ _
                                         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q19 :)
                                       exact Transfer.doneClose _ _ q21))⟩
instance : Inv k.K := ⟨fun x => Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) (fun ρ => (delta% (delta% ρ.1).2).K) (fun ρ => (delta% ρ.2)⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
  (delta% ρ.2).K) (K k) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) (K k) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                       (q4.run i)).K) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                       (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (K k) _ x _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q7 :);
                                       have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) (fun ρ => ρ.1.2.K) (fun ρ => ρ.2⁻¹) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (K k)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) (K k) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                                       (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2
                                       (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q13 :)
                                     exact Transfer.doneClose _ _ q15))⟩
instance : Div k.K := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) × (delta% (delta% ρ.1).2).K) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) / (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) (fun ρ => (delta% (delta% ρ.1).2).K) (K k) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (K k)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) y) (K k) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                         (q4.run i)).K) (q6 : Rep q4.stage x q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → (q2 (q4.run (q7.run i))).K) (q9 : Rep q7.stage y q8) =>
                                         have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                         (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (K k) _ x _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ρ.1.2.K) (K k) _ y _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage
                                         ((ρ : (ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) × ρ.1.2.K) (fun ρ => ρ.1.1.2.K) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) (fun ρ => ρ.1.2.K) (K k)
                                         (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (K k) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) y) (K k) (fun i =>
                                         ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ k q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (K k) _ _
                                         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q19 :)
                                       exact Transfer.doneClose _ _ q21))⟩

variable (I J : Obj)

instance : Zero (k.mat I J) := ⟨(Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => 0) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
  (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) (mat k I J) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                       (GermKit.U.standard (Type _)) _ J _ q4 q8 q5 :); have q13 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ k _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1
                                       ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField)
                                       (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
                                       (Type _)) Transfer.Prog.empty I) J) k) (mat k I J) (fun i => ⟨⟨⟨PUnit.unit, q2 i⟩, q4 i⟩, q6 i⟩) q10 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                       (Type 1) StationField) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q15 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q17 :)
                                     exact Transfer.doneClose _ _ q19)))⟩
open Classical in
instance : One (k.mat I I) := ⟨(Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Type _) × StationField) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _)
  (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) k) (mat k I I :) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                      (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2 q6 q3 :); have q12 := (fun
                                      (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 k q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q4 q7 q5 :);
                                      have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q4 q6 q5 :);
                                      have q11 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × Type _) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ρ.2.K) (fun ρ => 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
                                      StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) k) (mat k I I :) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q10 q9 :);
                                      (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q12 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q14 :)
                                    exact Transfer.doneClose _ _ q16)))⟩
instance : Add (k.mat I J) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) × Matrix
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (fun ρ => Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (mat k I J) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (mat k I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ =>
  StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
  (Type _)) Transfer.Prog.empty I) J) k) x) y) (mat k I J) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                                 (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q33 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                 (GermKit.U.standard (Type _)) _ J _ q4 q8 q5 :); have q31 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 StationField) (fixed StationField) _ k _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q30 := (fun (q12 : Reidx q1)
                                                 (q13 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run i)) (q4 (q12.run i)) (q6 (q12.run i)).K) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                 (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                 (GermKit.U.standard (Type _)) _ J _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i =>
                                                 q6 (q12.run i)) q16 (Rep.reidx q7 q12) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q29 := (fun (q19 : Reidx q12.stage)
                                                 (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run (q19.run i))) (q4 (q12.run (q19.run i))) (q6 (q12.run (q19.run i))).K) (q21 : Rep q19.stage y q20) =>
                                                 have q22 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                                                 (Rep.reidx q3 q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q4 (q12.run (q19.run i))) q22 (Rep.reidx
                                                 (Rep.reidx q5 q12) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q12.run (q19.run i))) q23 (Rep.reidx
                                                 (Rep.reidx q7 q12) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I J) _ x _ (fun i => q13 (q19.run i)) q24
                                                 (@Rep.reidx _ _ _ x q13 q14 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) (mat k I J) _ y _ q20 q25 q21 :);
                                                 have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q28 := (@Transfer.Prog.fits q19.stage
                                                 ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) × Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
                                                 (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K)
                                                 (mat k I J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I J) (Transfer.Prog.push
                                                 ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) x) y) (mat k I J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run i))⟩, q4 (q12.run
                                                 (q19.run i))⟩, q6 (q12.run (q19.run i))⟩, q13 (q19.run i)⟩, q20 i⟩) q26 q27 :); (Transfer.doneBase q19.stage _ q28 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q18 q29 :) :);
                                                 (Transfer.discharge _ _ (mat k I J) _ _ q11 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q35 :)
                                               exact Transfer.doneClose _ _ q37))⟩
instance : Sub (k.mat I J) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) × Matrix
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (fun ρ => Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => (delta% (delta% ρ.1).2) - (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (mat k I J) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (mat k I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ =>
  StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
  (Type _)) Transfer.Prog.empty I) J) k) x) y) (mat k I J) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                                 (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q33 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                 (GermKit.U.standard (Type _)) _ J _ q4 q8 q5 :); have q31 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 StationField) (fixed StationField) _ k _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q30 := (fun (q12 : Reidx q1)
                                                 (q13 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run i)) (q4 (q12.run i)) (q6 (q12.run i)).K) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                 (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                 (GermKit.U.standard (Type _)) _ J _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i =>
                                                 q6 (q12.run i)) q16 (Rep.reidx q7 q12) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q29 := (fun (q19 : Reidx q12.stage)
                                                 (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run (q19.run i))) (q4 (q12.run (q19.run i))) (q6 (q12.run (q19.run i))).K) (q21 : Rep q19.stage y q20) =>
                                                 have q22 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                                                 (Rep.reidx q3 q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q4 (q12.run (q19.run i))) q22 (Rep.reidx
                                                 (Rep.reidx q5 q12) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q12.run (q19.run i))) q23 (Rep.reidx
                                                 (Rep.reidx q7 q12) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I J) _ x _ (fun i => q13 (q19.run i)) q24
                                                 (@Rep.reidx _ _ _ x q13 q14 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) (mat k I J) _ y _ q20 q25 q21 :);
                                                 have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q28 := (@Transfer.Prog.fits q19.stage
                                                 ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) × Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K)
                                                 (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K)
                                                 (mat k I J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I J) (Transfer.Prog.push
                                                 ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _))
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) x) y) (mat k I J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run i))⟩, q4 (q12.run
                                                 (q19.run i))⟩, q6 (q12.run (q19.run i))⟩, q13 (q19.run i)⟩, q20 i⟩) q26 q27 :); (Transfer.doneBase q19.stage _ q28 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q18 q29 :) :);
                                                 (Transfer.discharge _ _ (mat k I J) _ _ q11 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q35 :)
                                               exact Transfer.doneClose _ _ q37))⟩
instance : Neg (k.mat I J) := ⟨fun x => Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => Matrix
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (fun ρ => -(delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (mat k I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) x) (mat k I J) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                               (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                               (GermKit.U.standard (Type _)) _ J _ q4 q8 q5 :); have q22 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                               (fixed StationField) _ k _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q21 := (fun (q12 : Reidx q1)
                                               (q13 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run i)) (q4 (q12.run i)) (q6 (q12.run i)).K) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                               (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                               (GermKit.U.standard (Type _)) _ J _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6
                                               (q12.run i)) q16 (Rep.reidx q7 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I J) _ x _ q13 q17 q14 :);
                                               have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q20 := (@Transfer.Prog.fits q12.stage
                                               ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => -ρ.2) (Transfer.Prog.push
                                               ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ =>
                                               StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
                                               (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) x) (mat k I J) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4 (q12.run i)⟩, q6 (q12.run i)⟩, q13 i⟩) q18 q19 :);
                                               (Transfer.doneBase q12.stage _ q20 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q22 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q26 :)
                                             exact Transfer.doneClose _ _ q28))⟩
instance : SMul k.K (k.mat I J) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × (delta% (delta% (delta% ρ.1).1).2).K) × Matrix (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun ρ => Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K)
  (fun ρ => (delta% (delta% ρ.1).2) • (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (mat k I J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K) (K k)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _))
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) J) x) y) (mat k I J) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q33 := (fun (q4 : Reidx q1)
                                                      (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).K) (q6 : Rep q4.stage x q5) => have q7 := (@Transfer.tr_std q4.stage (Type (_ + 1)) (Type _) :); have q10 := (@Transfer.tr_std q4.stage
                                                      (Type (_ + 1)) (Type _) :); have q32 := (fun (q8 : ShelfModel.Sample → Type _) (q9 : Rep q4.stage I q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                                      (Type _)) _ I _ q8 (@Transfer.Prog.models_empty q4.stage) q9 :); have q31 := (fun (q11 : ShelfModel.Sample → Type _) (q12 : Rep q4.stage J q11) =>
                                                      have q14 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ q11 q13 q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                      (fixed StationField) _ k _ (fun i => q2 (q4.run i)) q14 (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q30 := (fun
                                                      (q17 : Reidx q4.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q8 (q17.run i)) (q11 (q17.run i)) (q2 (q4.run (q17.run i))).K) (q19 : Rep q17.stage y q18) =>
                                                      have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
                                                      (Rep.reidx q3 q4) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q8 (q17.run i)) q20 (Rep.reidx q9 q17) :);
                                                      have q22 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q11 (q17.run i)) q21 (Rep.reidx q12 q17) :);
                                                      have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K) (K k) _ x _ (fun i => q5 (q17.run i)) q22 (Rep.reidx q6 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (mat k I J) _ y _ q18 q23 q19 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q8
                                                      (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q9 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q11
                                                      (q17.run i)) q25 (Rep.reidx q12 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run (q17.run i))) q26 (Rep.reidx
                                                      (Rep.reidx q3 q4) q17) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q27 :); have q29 := (@Transfer.Prog.fits q17.stage
                                                      ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ =>
                                                      ρ.1.2 • ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (mat k I J)
                                                      (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => ρ.1.1.2.K) (K k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type _)
                                                      (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _))
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) I) J) x) y) (mat k I J) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q17.run i))⟩, q8
                                                      (q17.run i)⟩, q11 (q17.run i)⟩, q5 (q17.run i)⟩, q18 i⟩) q24 q28 :); (Transfer.doneBase q17.stage _ q29 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q16 q30 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ q10 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q32 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) q33 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q35 :)
                                                    exact Transfer.doneClose _ _ q37))⟩
instance (L : Obj) [h : HFinite J] : HMul (k.mat I J) (k.mat J L) (k.mat I L) :=
  ⟨fun x y => @Transfer.Prog.read ((ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite (delta% (delta% (delta% ρ.1).1).2) }) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)
    (fun ρ => Matrix (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) (fun
    (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite (delta% (delta% (delta% ρ.1).1).2) }) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) =>
    @HMul.hMul (Matrix (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) (Matrix
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) (Matrix
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (@Fintype.ofFinite (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (((fun hpb0 => (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact @Subtype.property ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _) (fun ρ =>
                     Finite ρ.1.1.2) hpb0.fst.fst))) : ∀ (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite (delta% (delta% (delta% ρ.1).1).2) }) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K), Finite (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) ρ)) _ _) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite (delta% (delta% (delta% ρ.1).1).2) }) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) (fun (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite (delta% (delta% (delta% ρ.1).1).2) }) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) => Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (mat k J L) (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite (delta% (delta% (delta% ρ.1).1).2) } (fun (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite (delta% (delta% (delta% ρ.1).1).2) }) => Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K) (mat k I J) (Transfer.Prog.assumeProof ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _) => Finite (delta% (delta% (delta% ρ.1).1).2)) (HFinite J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) L) h) x) y) (mat k I L) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   let q12 := fixed StationField
                   have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 J q2) => have q4 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                     (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q49 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) =>
                     have q7 := (@Transfer.tr_std q5.stage (Type (_ + 1)) (Type _) :); have q48 := (fun (q8 : ShelfModel.Sample → Type _) (q9 : Rep q5.stage I q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                     (GermKit.U.standard (Type _)) _ I _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q2 (q5.run i)) q13
                     (Rep.reidx q3 q5) :); have q46 := (fun (q10 : ShelfModel.Sample → StationField) (q11 : Rep q5.stage k q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ k _ q10 q14 q11 :);
                     have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q45 := (fun (q17 : Reidx q5.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q8 (q17.run i)) (q2 (q5.run (q17.run i))) (q10
                     (q17.run i)).K) (q19 : Rep q17.stage x q18) => have q20 := (@Transfer.tr_std q17.stage (Type (_ + 1)) (Type _) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i =>
                     q2 (q5.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q5) q17) :); have q44 := (fun (q21 : ShelfModel.Sample → Type _) (q22 : Rep q17.stage L q21) =>
                     have q24 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ L _ q21 q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ k _ (fun i => q10 (q17.run i)) q24
                     (Rep.reidx q11 q17) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q25 :); have q43 := (fun (q27 : Reidx q17.stage) (q28 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q17.run
                     (q27.run i)))) (q21 (q27.run i)) (q10 (q17.run (q27.run i))).K) (q29 : Rep q27.stage y q28) => have q31 := (fun (q30 : ShelfModel.Sample) => q6 (q17.run (q27.run q30)) :); have q32 := (Transfer.Prog.models_push _
                     (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q8 (q17.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q9 q17) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q2 (q5.run (q17.run (q27.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                     StationField) q12 _ k _ (fun i => q10 (q17.run (q27.run i))) q33 (Rep.reidx (Rep.reidx q11 q17) q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ L _ (fun i => q21
                     (q27.run i)) q34 (Rep.reidx q22 q27) :); have q36 := (@Transfer.Prog.models_assumeProof q27.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _) (fun ρ => Finite ρ.1.1.2) _
                     (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ =>
                     StationField) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
                     (Type _)) Transfer.Prog.empty I) J) k) L) h (fun i => ⟨⟨⟨⟨PUnit.unit, q8 (q17.run (q27.run i))⟩, q2 (q5.run (q17.run (q27.run i)))⟩, q10 (q17.run (q27.run i))⟩, q21 (q27.run i)⟩) q31 q35 :);
                     have q37 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (mat k I J) _ x _ (fun i => q18 (q27.run i)) q36 (@Rep.reidx _ _ _ x q18 q19 q27) :); have q38 := (Transfer.Prog.models_push _
                     (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat k J L) _ y _ q28 q37 q29 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ L _ (fun i => q21 (q27.run i)) q32
                     (Rep.reidx q22 q27) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) q12 _ k _ (fun i => q10 (q17.run (q27.run i))) q39 (Rep.reidx (Rep.reidx q11 q17) q27) :);
                     have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q40 :); have q42 := (@Transfer.Prog.fits q27.stage
                     ((ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) × Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ =>
                     Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K) (fun
                     (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) × Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @HMul.hMul
                     (Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K) (Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K)
                     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.1.2 ρ.1.1.2) _ _) ρ.1.2 ρ.2) (Transfer.Prog.push
                     ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun
                     (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (mat k J L)
                     (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite ρ.1.1.2 } (fun
                     (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _ // Finite ρ.1.1.2 }) => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (mat k I J) (Transfer.Prog.assumeProof
                     ((_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Type _) => Finite ρ.1.1.2) (HFinite J) (Transfer.Prog.push
                     ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push
                     ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) => StationField) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => Type _)
                     (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) L) h) x) y) (mat k I L) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q8 (q17.run
                     (q27.run i))⟩, q2 (q5.run (q17.run (q27.run i)))⟩, q10 (q17.run (q27.run i))⟩, q21 (q27.run i)⟩, q6 (q17.run (q27.run i))⟩, q18 (q27.run i)⟩, q28 i⟩) q38 q41 :); (Transfer.doneBase q27.stage _ q42 :) :);
                     (Transfer.discharge _ _ (mat k J L) _ _ q26 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ q20 q44 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q16 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
                     (@Transfer.tr_std q5.stage (Type 1) StationField) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q48 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q49 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q50 :)
                   exact Transfer.doneClose _ _ q52))⟩

variable {k I J}

instance : CoeFun (k.mat I J) (fun _ => I → J → k.K) where
  coe A i j := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
    (delta% ρ.2).K) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
    (delta% ρ.2).K) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2)) J (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2)) I (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ => Matrix
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2).K) (mat k I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) A) i) j) (K k) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q37 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                      (Type _)) _ J _ q4 q8 q5 :); have q35 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q6 q9 q7 :);
                      have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q34 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run i)) (q4 (q12.run i)) (q6
                      (q12.run i)).K) (q14 : Rep q12.stage A q13) => have q32 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q12.run (q15.run i))) (q17 : Rep q15.stage i q16) => have q30 := (fun (q18 : Reidx q15.stage)
                      (q19 : (i : ShelfModel.Sample) → q4 (q12.run (q15.run (q18.run i)))) (q20 : Rep q18.stage j q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q12.run
                      (q15.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q15) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _
                      (fun i => q4 (q12.run (q15.run (q18.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q15) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q12.run
                      (q15.run (q18.run i)))) q22 (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q15) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I J) _ A _ (fun i => q13 (q15.run
                      (q18.run i))) q23 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q13 q14 q15) q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) I _ i _ (fun i => q16 (q18.run i)) q24 (Rep.reidx q17 q18) :);
                      have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2) J _ j _ q19 q25 q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q6 (q12.run (q15.run
                      (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q15) q18) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q27 :);
                      have q29 := (@Transfer.Prog.fits q18.stage ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) × ρ.1.1.1.2) × ρ.1.1.1.2) (fun ρ => ρ.1.1.1.2.K) (fun ρ =>
                      ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) × ρ.1.1.1.2) (fun ρ => ρ.1.1.1.2) J (Transfer.Prog.push
                      ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) × Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (fun ρ => ρ.1.1.1.2) I (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × StationField) (fun ρ =>
                      Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) (mat k I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _)
                      (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) k) A) i) j) (K k) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q15.run
                      (q18.run i)))⟩, q4 (q12.run (q15.run (q18.run i)))⟩, q6 (q12.run (q15.run (q18.run i)))⟩, q13 (q15.run (q18.run i))⟩, q16 (q18.run i)⟩, q19 i⟩) q26 q28 :); (Transfer.doneBase q18.stage _ q29 :) :);
                      (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q12) q15) q30 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q12) q32 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q34 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q37 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q39 :)
                    exact Transfer.doneClose _ _ q41))

def scalar (I : Obj) (x : k.K) : k.mat I I := x • 1
def Whole (x : k.K) := Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) (fun ρ => IsIntegral ℤ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (K k)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x)
def home (x : k.K) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × StationField) × (delta% ρ.2).K) (fun ρ => ℝ) (fun ρ => house (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => (delta% ρ.2).K) (K k)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) x) (fixed ℝ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).K)
                                  (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                  have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K) (K k) _ x _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => house ρ.2) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :);
                                  (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (K k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2
                                  (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q12 :)
                                exact Transfer.doneClose _ _ q14))
def OK (A : k.mat I J) := Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => Integral (delta% ρ.2))
  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (mat k I J) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  StationField) (fixed StationField) Transfer.Prog.empty k) I) J) A)
def ht (A : k.mat I J) : ℝˢ := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => ℝ) (fun ρ => rowHt
  (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (mat k I J) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  StationField) (fixed StationField) Transfer.Prog.empty k) I) J) A) (fixed ℝ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                      (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                      (GermKit.U.standard (Type _)) _ J _ q4 q8 q5 :); have q21 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                      (fixed StationField) _ k _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q20 := (fun (q12 : Reidx q1)
                                      (q13 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run i)) (q4 (q12.run i)) (q6 (q12.run i)).K) (q14 : Rep q12.stage A q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                      (fixed StationField) _ k _ (fun i => q6 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q7 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                      (Type _)) _ I _ (fun i => q2 (q12.run i)) q15 (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q4 (q12.run i)) q16
                                      (Rep.reidx q5 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ q13 q17 q14 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                      rowHt ρ.2) _ (fixed ℝ) _ q18 (@Transfer.tr_std q12.stage Type ℝ) :); (Transfer.doneBase q12.stage _ q19 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q1 (Type 1) StationField) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q23 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q25 :)
                                    exact Transfer.doneClose _ _ q27))
def price (A : k.mat I J) : ℝˢ := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (fun ρ => ℝ) (fun ρ => rowPrice
  (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2).K) (mat k I J) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  StationField) (fixed StationField) Transfer.Prog.empty k) I) J) A) (fixed ℝ) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                         (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                         (GermKit.U.standard (Type _)) _ J _ q4 q8 q5 :); have q21 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 k q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                         (fixed StationField) _ k _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q20 := (fun (q12 : Reidx q1)
                                         (q13 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run i)) (q4 (q12.run i)) (q6 (q12.run i)).K) (q14 : Rep q12.stage A q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                         (fixed StationField) _ k _ (fun i => q6 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q7 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                         (Type _)) _ I _ (fun i => q2 (q12.run i)) q15 (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q4 (q12.run i)) q16
                                         (Rep.reidx q5 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ q13 q17 q14 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                         rowPrice ρ.2) _ (fixed ℝ) _ q18 (@Transfer.tr_std q12.stage Type ℝ) :); (Transfer.doneBase q12.stage _ q19 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q11 q20 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q23 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q25 :)
                                       exact Transfer.doneClose _ _ q27))
def total {P : Obj} (f : P ⟶ᵢ k.mat I J) : ℝˢ := Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) × ((delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)) (fun ρ => ℝ) (fun ρ => commonPrice (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _) × Type _) (fun ρ =>
  (delta% (delta% (delta% ρ.1).1).2) → Matrix (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (Arr P (mat k I J)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type _) × Type _)
  (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type _)
  (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) P) I) J) f) (fixed ℝ) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 P q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                        (GermKit.U.standard (Type _)) _ P _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → Type _) (q5 : Rep q1 I q4) =>
                                                        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q30 := (fun
                                                        (q6 : ShelfModel.Sample → Type _) (q7 : Rep q1 J q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ q6 q11 q7 :); have q28 := (fun
                                                        (q8 : ShelfModel.Sample → StationField) (q9 : Rep q1 k q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q8 q12 q9 :);
                                                        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _
                                                        (mat k I J) _ (fun i => Matrix (q4 i) (q6 i) (q8 i).K) q10 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q26 := (fun (q17 : Reidx q1)
                                                        (q18 : (i : ShelfModel.Sample) → q2 (q17.run i) → Matrix (q4 (q17.run i)) (q6 (q17.run i)) (q8 (q17.run i)).K) (q19 : Rep q17.stage f q18) => have q20 := (Transfer.Prog.models_push _
                                                        (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q8 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q9 q17) :); have q21 := (Transfer.Prog.models_push _
                                                        (fun ρ => Type _) (GermKit.U.standard (Type _)) _ P _ (fun i => q2 (q17.run i)) q20 (Rep.reidx q3 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                        (GermKit.U.standard (Type _)) _ I _ (fun i => q4 (q17.run i)) q21 (Rep.reidx q5 q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _
                                                        (fun i => q6 (q17.run i)) q22 (Rep.reidx q7 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr P
                                                        (mat k I J)) _ f _ q18 q23 q19 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => commonPrice ρ.2) _ (fixed ℝ) _ q24 (@Transfer.tr_std q17.stage Type ℝ) :);
                                                        (Transfer.doneBase q17.stage _ q25 :) :); (Transfer.discharge _ _ (Arr P (mat k I J)) _ _ q16 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                        (Type 1) StationField) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _)
                                                        (Type _)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q34 :)
                                                      exact Transfer.doneClose _ _ q36))

def Full [h : HFinite I] (A : k.mat I I) :=
  @Transfer.Prog.readProp ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (fun
    (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) => @Function.Injective
    ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2).K) ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2).K) (@Matrix.mulVec (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2).K _ (@Fintype.ofFinite (delta% (delta% (delta% (delta% ρ.1).1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Type _) × StationField) (fun ρ =>
         Finite ρ.1.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K), Finite (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ)) (delta% ρ.2))) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type _) × StationField // Finite (delta% (delta% ρ.1).2) }) => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2).K) (mat k I I :) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type _) × StationField) (fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × StationField) => Finite (delta% (delta% ρ.1).2)) (HFinite I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun (ρ : (_ : PUnit.{1}) × Type _) => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) k) h) A)

variable (k) in
def nz (n : ℤˢ) : k.K := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × ℤ) (fun ρ => (delta% (delta% ρ.1).2).K) (fun ρ => Int.cast (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ℤ) (fixed ℤ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) n) (K k) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 n q2) => have q10 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 k q4) =>
                                have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                (fixed ℤ) _ n _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q6 :); have q9 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × StationField) × ℤ) (fun ρ => ρ.1.2.K) (fun ρ =>
                                Int.cast ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) n) (K k) (fun i =>
                                ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q8 :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q10 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q12 :)
                              exact Transfer.doneClose _ _ q14))
variable (k) in
def nn (n : ℕˢ) : k.K := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => (delta% (delta% ρ.1).2).K) (fun ρ => Nat.cast (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) n) (K k) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q10 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 k q4) =>
                                have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                (fixed ℕ) _ n _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q6 :); have q9 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ =>
                                Nat.cast ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) n) (K k) (fun i =>
                                ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q8 :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q10 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                              exact Transfer.doneClose _ _ q14))

theorem price_nonneg [i : HFinite I] [j : HFinite J] (A : k.mat I J) : 0 ≤ price A := by
  (suffices q0 : ∀ {I : Type u_1} [i : Finite I] {J : Type u_2} [j : Finite J] {k : StationField} (A : Matrix I J k.K), 0 ≤ rowPrice A from (by
      set_option backward.isDefEq.respectTransparency false in
      have q49 := fun (q23 : ShelfModel.Stage) => have q47 := (fun (q24 : ShelfModel.Sample → Type u_1) (q25 : Rep q23 I q24) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q24
        (@Transfer.Prog.models_empty q23) q25 :); have q45 := (fun (q26 : ShelfModel.Sample → Type u_2) (q27 : Rep q23 J q26) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
        (Type u_2)) _ J _ q26 q30 q27 :); have q43 := (fun (q28 : ShelfModel.Sample → StationField) (q29 : Rep q23 k q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q28 q31 q29 :);
        have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q32 :); have q42 := (fun (q34 : Reidx q23) (q35 : (i : ShelfModel.Sample) → Matrix (q24 (q34.run i)) (q26 (q34.run i)) (q28 (q34.run i)).K)
        (q36 : Rep q34.stage A q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q28 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q29 q34) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q24 (q34.run i)) q37 (Rep.reidx q25 q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
        (GermKit.U.standard (Type u_2)) _ J _ (fun i => q26 (q34.run i)) q38 (Rep.reidx q27 q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ q35 q39 q36 :);
        have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => rowPrice ρ.2) _ (fixed ℝ) _ q40 (@Transfer.tr_std q34.stage Type ℝ) :); (Transfer.doneBase q34.stage _ q41 :) :); (Transfer.discharge _ _ (mat k I J) _ _ q33 q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) StationField) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (u_2 + 1)) (Type u_2)) q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (u_1 + 1)) (Type u_1)) q47 :)
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q66 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (u_2 + 1)) (Type u_2) :);
        have q65 := (fun (q8 : ShelfModel.Sample → Type u_2) (q9 : Rep q5.stage J q8) => have q10 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8
        (@Transfer.Prog.models_empty _) q9)) :); have q64 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _
        (fun i => q8 (q11.run i)) q15 (Rep.reidx q9 q11) :); have q62 := (fun (q13 : ShelfModel.Sample → StationField) (q14 : Rep q11.stage k q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ k _ q13 q16 q14 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q61 := (fun (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run
        (q11.run (q19.run i)))) (q8 (q11.run (q19.run i))) (q13 (q19.run i)).K) (q21 : Rep q19.stage A q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage)
        (@Transfer.tr_std q19.stage ℝ 0) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q13 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q14 q19) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run (q19.run i)))) q50 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q19) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q8 (q11.run (q19.run i))) q51 (Rep.reidx (Rep.reidx q9 q11) q19) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I J) _ A _ q20 q52 q21 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (price A) _
        (fun i => rowPrice (q20 i)) q22 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q59 := (fun (q57 : ShelfModel.Sample) => @q0 _ (q6 (q11.run (q19.run q57))) _ (q12 (q19.run q57)) (q13
        (q19.run q57)) (q20 q57) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q56 q59) :) :); (Transfer.discharge _ _ (mat k I J) _ _ q18 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage
        (Type 1) StationField) q62 :) :); (Transfer.dischargeProof _ _ _ j _ q10 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q65 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q66 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q67 :)
      exact Transfer.doneClose _ _ q69); clear k I J price_nonneg i j A; intro I i J j k A); exact rowPrice_nonneg _

theorem price_mul [i : HFinite I] [j : HFinite J] {L : Obj} [l : HFinite L]
    (A : k.mat I J) (B : k.mat J L) :
    price (A * B) ≤ price A + price B := by
  (suffices q0 : ∀ {x10 : Type u_1}, ∀ [x11 : Finite x10], ∀ {x12 : Type u_2}, ∀ [x13 : Finite x12], ∀ {x14 : Type u_3}, ∀ [x15 : Finite x14], ∀ {x16 : StationField}, ∀ (x17 : Matrix x10 x12 x16.K), ∀ (x18 : Matrix x12 x14 x16.K), @LE.le ℝ _
     (@rowPrice x16.K x10 x14 _ (@HMul.hMul (Matrix x10 x12 x16.K) (Matrix x12 x14 x16.K) (Matrix x10 x14 x16.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x10 x12 x14 x16.K (@Fintype.ofFinite x12 (instHMulElMatOfHFinite._proof_3
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, x10⟩, x12⟩, x16⟩, x14⟩, x13⟩, x17⟩, x18⟩)) _ _) x17 x18)) (rowPrice x17 + rowPrice x18) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q21 := fixed StationField
      let q29 := mat k I J
      let q37 := mat k J L
      have q64 := fun (q38 : ShelfModel.Stage) => have q62 := (fun (q39 : ShelfModel.Sample → Type u_1) (q40 : Rep q38 I q39) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q39
        (@Transfer.Prog.models_empty q38) q40 :); have q60 := (fun (q41 : ShelfModel.Sample → Type u_3) (q42 : Rep q38 L q41) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard
        (Type u_3)) _ L _ q41 q45 q42 :); have q58 := (fun (q43 : ShelfModel.Sample → StationField) (q44 : Rep q38 k q43) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ q43 q46 q44 :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q47 :); have q57 := (fun (q49 : Reidx q38) (q50 : (i : ShelfModel.Sample) → Matrix (q39 (q49.run i)) (q41 (q49.run i)) (q43 (q49.run i)).K)
        (q51 : Rep q49.stage (A * B) q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ (fun i => q43 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q44 q49) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q39 (q49.run i)) q52 (Rep.reidx q40 q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u_3)
        (GermKit.U.standard (Type u_3)) _ L _ (fun i => q41 (q49.run i)) q53 (Rep.reidx q42 q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I L) _ (A * B) _ q50 q54 q51 :);
        have q56 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => rowPrice ρ.2) _ (fixed ℝ) _ q55 (@Transfer.tr_std q49.stage Type ℝ) :); (Transfer.doneBase q49.stage _ q56 :) :); (Transfer.discharge _ _ (mat k I L) _ _ q48 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) StationField) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type (u_3 + 1)) (Type u_3)) q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type (u_1 + 1)) (Type u_1)) q62 :)
      let q104 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ =>
        StationField) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) k) L
      have q121 := fun (q69 : ShelfModel.Stage) => have q119 := (fun (q70 : ShelfModel.Sample → Type u_2) (q71 : Rep q69 J q70) => have q72 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q69 _ _ _ _
        (@Transfer.Prog.models_push q69 (PUnit.{1}) _ _ _ J _ q70 (@Transfer.Prog.models_empty q69) q71)) :); have q118 := (fun (q73 : Reidx q69) (q74 : ∀ (i : ShelfModel.Sample), Finite (q70 (q73.run i))) =>
        have q75 := (@Transfer.tr_std q73.stage (Type (u_1 + 1)) (Type u_1) :); have q117 := (fun (q76 : ShelfModel.Sample → Type u_1) (q77 : Rep q73.stage I q76) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ q76 (@Transfer.Prog.models_empty q73.stage) q77 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q70 (q73.run i)) q80
        (Rep.reidx q71 q73) :); have q115 := (fun (q78 : ShelfModel.Sample → StationField) (q79 : Rep q73.stage k q78) => have q82 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ q78 q81 q79 :);
        have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q82 :); have q114 := (fun (q84 : Reidx q73.stage) (q85 : (i : ShelfModel.Sample) → Matrix (q76 (q84.run i)) (q70 (q73.run (q84.run i))) (q78
        (q84.run i)).K) (q86 : Rep q84.stage A q85) => have q87 := (@Transfer.tr_std q84.stage (Type (u_3 + 1)) (Type u_3) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q70
        (q73.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q71 q73) q84) :); have q113 := (fun (q88 : ShelfModel.Sample → Type u_3) (q89 : Rep q84.stage L q88) => have q91 := (Transfer.Prog.models_push _
        (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ L _ q88 q90 q89 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ (fun i => q78 (q84.run i)) q91 (Rep.reidx q79 q84) :);
        have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q92 :); have q112 := (fun (q94 : Reidx q84.stage) (q95 : (i : ShelfModel.Sample) → Matrix (q70 (q73.run (q84.run (q94.run i)))) (q88 (q94.run i))
        (q78 (q84.run (q94.run i))).K) (q96 : Rep q94.stage B q95) => have q98 := (fun (q97 : ShelfModel.Sample) => q74 (q84.run (q94.run q97)) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q76 (q84.run (q94.run i))) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx (Rep.reidx q77 q84) q94) :); have q100 := (Rep.reidx (Rep.reidx (Rep.reidx q71 q73) q84) q94 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q70 (q73.run (q84.run (q94.run i)))) q99 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q21 _ k _ (fun i => q78 (q84.run (q94.run i))) q101 (Rep.reidx (Rep.reidx q79 q84) q94) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ L _ (fun i => q88
        (q94.run i)) q102 (Rep.reidx q89 q94) :); have q105 := (@Transfer.Prog.models_assumeProof q94.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3) (fun ρ => Finite ρ.1.1.2) _ q104 j (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q76 (q84.run (q94.run i))⟩, q70 (q73.run (q84.run (q94.run i)))⟩, q78 (q84.run (q94.run i))⟩, q88 (q94.run i)⟩) q98 q103 :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q29 _ A _ (fun i => q85 (q94.run i)) q105 (@Rep.reidx _ q29 _ A q85 q86 q94) :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q37 _ B _ q95 q106 q96 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ L _ (fun i => q88 (q94.run i)) q99 (Rep.reidx q89 q94) :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ (fun i => q78 (q84.run (q94.run i))) q108 (Rep.reidx (Rep.reidx q79 q84) q94) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q109 :); have q111 := (@Transfer.Prog.fits q94.stage
        ((ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3 // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) × Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ =>
        Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K) (fun
        (ρ : (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3 // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) × Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) => @HMul.hMul
        (Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K) (Matrix ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K)
        (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.1.2 ρ.1.1.2) _ _) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3 // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun
        (ρ : (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3 // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q37
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3 // Finite ρ.1.1.2 } (fun
        (ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3 // Finite ρ.1.1.2 }) => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q29 (Transfer.Prog.assumeProof
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3) => Finite ρ.1.1.2) (HFinite J) q104 j) A) B)
        (mat k I L) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q76 (q84.run (q94.run i))⟩, q70 (q73.run (q84.run (q94.run i)))⟩, q78 (q84.run (q94.run i))⟩, q88 (q94.run i)⟩, q74 (q84.run (q94.run i))⟩, q85 (q94.run i)⟩, q95 i⟩) q107 q110 :);
        (Transfer.doneBase q94.stage _ q111 :) :); (Transfer.discharge _ _ q37 _ _ q93 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ q87 q113 :) :); (Transfer.discharge _ _ q29 _ _ q83 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q73.stage (Type 1) StationField) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ q75 q117 :) :); (Transfer.dischargeProof _ _ _ j _ q72 q118 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type (u_2 + 1)) (Type u_2)) q119 :)
      have q136 := @instAddHy._proof_1 ℝ Real.instAdd (price A) (price B)
      have q163 := fun (q137 : ShelfModel.Stage) => have q138 := (@Transfer.tr_std q137 (Type (u_1 + 1)) (Type u_1) :); have q141 := (@Transfer.tr_std q137 (Type (u_2 + 1)) (Type u_2) :); have q162 := (fun
        (q139 : ShelfModel.Sample → Type u_1) (q140 : Rep q137 I q139) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q139 (@Transfer.Prog.models_empty q137) q140 :); have q161 := (fun
        (q142 : ShelfModel.Sample → Type u_2) (q143 : Rep q137 J q142) => have q147 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q142 q146 q143 :); have q159 := (fun
        (q144 : ShelfModel.Sample → StationField) (q145 : Rep q137 k q144) => have q148 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ q144 q147 q145 :); have q149 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q148 :); have q158 := (fun (q150 : Reidx q137) (q151 : (i : ShelfModel.Sample) → Matrix (q139 (q150.run i)) (q142 (q150.run i)) (q144 (q150.run i)).K) (q152 : Rep q150.stage A q151) =>
        have q153 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ (fun i => q144 (q150.run i)) (@Transfer.Prog.models_empty q150.stage) (Rep.reidx q145 q150) :); have q154 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q139 (q150.run i)) q153 (Rep.reidx q140 q150) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q142
        (q150.run i)) q154 (Rep.reidx q143 q150) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q29 _ A _ q151 q155 q152 :); have q157 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => rowPrice ρ.2) _
        (fixed ℝ) _ q156 (@Transfer.tr_std q150.stage Type ℝ) :); (Transfer.doneBase q150.stage _ q157 :) :); (Transfer.discharge _ _ q29 _ _ q149 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q137
        (Type 1) StationField) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ q141 q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ q138 q162 :)
      have q192 := fun (q166 : ShelfModel.Stage) => have q167 := (@Transfer.tr_std q166 (Type (u_2 + 1)) (Type u_2) :); have q170 := (@Transfer.tr_std q166 (Type (u_3 + 1)) (Type u_3) :); have q191 := (fun
        (q168 : ShelfModel.Sample → Type u_2) (q169 : Rep q166 J q168) => have q175 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q168 (@Transfer.Prog.models_empty q166) q169 :); have q190 := (fun
        (q171 : ShelfModel.Sample → Type u_3) (q172 : Rep q166 L q171) => have q176 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ L _ q171 q175 q172 :); have q188 := (fun
        (q173 : ShelfModel.Sample → StationField) (q174 : Rep q166 k q173) => have q177 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ q173 q176 q174 :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q177 :); have q187 := (fun (q179 : Reidx q166) (q180 : (i : ShelfModel.Sample) → Matrix (q168 (q179.run i)) (q171 (q179.run i)) (q173 (q179.run i)).K) (q181 : Rep q179.stage B q180) =>
        have q182 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ (fun i => q173 (q179.run i)) (@Transfer.Prog.models_empty q179.stage) (Rep.reidx q174 q179) :); have q183 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q168 (q179.run i)) q182 (Rep.reidx q169 q179) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ L _ (fun i => q171
        (q179.run i)) q183 (Rep.reidx q172 q179) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q37 _ B _ q180 q184 q181 :); have q186 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => rowPrice ρ.2) _
        (fixed ℝ) _ q185 (@Transfer.tr_std q179.stage Type ℝ) :); (Transfer.doneBase q179.stage _ q186 :) :); (Transfer.discharge _ _ q37 _ _ q178 q187 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q166
        (Type 1) StationField) q188 :) :); (Transfer.dischargeFixed _ _ _ _ _ q170 q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ q167 q191 :)
      have q213 := fun (q1 : ShelfModel.Stage) => have q211 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q210 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (u_2 + 1)) (Type u_2) :);
        have q209 := (fun (q8 : ShelfModel.Sample → Type u_2) (q9 : Rep q5.stage J q8) => have q10 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8
        (@Transfer.Prog.models_empty _) q9)) :); have q208 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q13 := (@Transfer.tr_std q11.stage (Type (u_3 + 1)) (Type u_3) :);
        have q207 := (fun (q14 : ShelfModel.Sample → Type u_3) (q15 : Rep q11.stage L q14) => have q16 := (Transfer.tr_fact (IsHFinite L) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ L _ q14
        (@Transfer.Prog.models_empty _) q15)) :); have q206 := (fun (q17 : Reidx q11.stage) (q18 : ∀ (i : ShelfModel.Sample), Finite (q14 (q17.run i))) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
        (GermKit.U.standard (Type u_2)) _ J _ (fun i => q8 (q11.run (q17.run i))) q22 (Rep.reidx (Rep.reidx q9 q11) q17) :); have q204 := (fun (q19 : ShelfModel.Sample → StationField) (q20 : Rep q17.stage k q19) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ q19 q23 q20 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q203 := (fun (q26 : Reidx q17.stage)
        (q27 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q17.run (q26.run i))))) (q8 (q11.run (q17.run (q26.run i)))) (q19 (q26.run i)).K) (q28 : Rep q26.stage A q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q8 (q11.run (q17.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q17) q26) :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ L _ (fun i => q14 (q17.run (q26.run i))) q30 (Rep.reidx (Rep.reidx q15 q17) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ (fun i => q19
        (q26.run i)) q31 (Rep.reidx q20 q26) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q32 :); have q202 := (fun (q34 : Reidx q26.stage) (q35 : (i : ShelfModel.Sample) → Matrix (q8 (q11.run
        (q17.run (q26.run (q34.run i))))) (q14 (q17.run (q26.run (q34.run i)))) (q19 (q26.run (q34.run i))).K) (q36 : Rep q34.stage B q35) => have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q17) q26) q34 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ (fun i => q19 (q26.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q20 q26) q34) :); have q67 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run (q17.run (q26.run (q34.run i)))))) q66 (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q11) q17) q26) q34) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u_3) (GermKit.U.standard (Type u_3)) _ L _ (fun i => q14 (q17.run (q26.run (q34.run i)))) q67 q65 :); have q123 := (fun
        (q122 : ShelfModel.Sample) => q12 (q17.run (q26.run (q34.run q122))) :); have q124 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q17) q26) q34 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run (q17.run (q26.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q11) q17) q26) q34) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q8 (q11.run (q17.run (q26.run (q34.run i))))) q125 q124 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => StationField) q21 _ k _ (fun i => q19 (q26.run (q34.run i))) q126 (Rep.reidx (Rep.reidx q20 q26) q34) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type u_3)
        (GermKit.U.standard (Type u_3)) _ L _ (fun i => q14 (q17.run (q26.run (q34.run i)))) q127 q65 :); have q129 := (@Transfer.Prog.models_assumeProof q34.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × StationField) × Type u_3) (fun ρ => Finite ρ.1.1.2) _ q104 j (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q17.run (q26.run (q34.run i)))))⟩, q8 (q11.run (q17.run (q26.run
        (q34.run i))))⟩, q19 (q26.run (q34.run i))⟩, q14 (q17.run (q26.run (q34.run i)))⟩) q123 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q29 _ A _ (fun i => q27 (q34.run i)) q129
        (@Rep.reidx _ q29 _ A q27 q28 q34) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q37 _ B _ q35 q130 q36 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q121) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (mat k I L) _ (A * B) _ (fun (x65 : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q5.run (q11.run (q17.run
        (q26.run (q34.run x65)))))) (q8 (q11.run (q17.run (q26.run (q34.run x65))))) (q19 (q26.run (q34.run x65))).K) (Matrix (q8 (q11.run (q17.run (q26.run (q34.run x65))))) (q14 (q17.run (q26.run (q34.run x65)))) (q19 (q26.run
        (q34.run x65))).K) (Matrix (q2 (q5.run (q11.run (q17.run (q26.run (q34.run x65)))))) (q14 (q17.run (q26.run (q34.run x65)))) (q19 (q26.run (q34.run x65))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q5.run (q11.run
        (q17.run (q26.run (q34.run x65)))))) (q8 (q11.run (q17.run (q26.run (q34.run x65))))) (q14 (q17.run (q26.run (q34.run x65)))) ((q19 (q26.run (q34.run x65))).K) (Fintype.ofFinite (q8 (q11.run (q17.run (q26.run (q34.run x65)))))) _ _)
        (q27 (q34.run x65)) (q35 x65)) q68 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (price (A * B)) _ (fun
        (x67 : ShelfModel.Sample) => @rowPrice ((q19 (q26.run (q34.run x67))).K) (q2 (q5.run (q11.run (q17.run (q26.run (q34.run x67)))))) (q14 (q17.run (q26.run (q34.run x67)))) _ (@HMul.hMul (Matrix (q2 (q5.run (q11.run (q17.run (q26.run
        (q34.run x67)))))) (q8 (q11.run (q17.run (q26.run (q34.run x67))))) (q19 (q26.run (q34.run x67))).K) (Matrix (q8 (q11.run (q17.run (q26.run (q34.run x67))))) (q14 (q17.run (q26.run (q34.run x67)))) (q19 (q26.run (q34.run x67))).K)
        (Matrix (q2 (q5.run (q11.run (q17.run (q26.run (q34.run x67)))))) (q14 (q17.run (q26.run (q34.run x67)))) (q19 (q26.run (q34.run x67))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q5.run (q11.run (q17.run (q26.run
        (q34.run x67)))))) (q8 (q11.run (q17.run (q26.run (q34.run x67))))) (q14 (q17.run (q26.run (q34.run x67)))) ((q19 (q26.run (q34.run x67))).K) (Fintype.ofFinite (q8 (q11.run (q17.run (q26.run (q34.run x67)))))) _ _) (q27
        (q34.run x67)) (q35 x67))) (@Transfer.Prog.models_empty q34.stage) q134 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q163) _ (@Transfer.Prog.models_push _ _ _ q29 _ A _ _
        (@Transfer.Prog.models_push _ _ _ _ _ J _ _ q67 q124) (@Rep.reidx _ q29 _ A q27 q28 q34)) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (price A) _ (fun i => rowPrice (q27 (q34.run i)))
        (@Transfer.Prog.models_empty q34.stage) q164 :); have q193 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q192) _ (@Transfer.Prog.models_push _ _ _ q37 _ B _ q35 (@Transfer.Prog.models_push _ _ _ _ _ L _ _
        (@Transfer.Prog.models_push _ _ _ _ _ J _ _ q66 q124) q65) q36) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (price B) _ (fun i => rowPrice (q35 i)) q165 q193 :); have q195 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (price A + price B) _ (fun i => rowPrice (q27 (q34.run i)) + rowPrice (q35 i)) q135 (Transfer.Prog.rep_read _ _ _ _ _ q136 _ q194) :); have q196 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q195 :); have q200 : (∀ (q197 : ShelfModel.Sample), @LE.le ℝ _ (@rowPrice ((q19 (q26.run (q34.run q197))).K) (q2 (q5.run (q11.run (q17.run (q26.run (q34.run q197)))))) (q14 (q17.run (q26.run (q34.run q197)))) _
                                    (@HMul.hMul (Matrix (q2 (q5.run (q11.run (q17.run (q26.run (q34.run q197)))))) (q8 (q11.run (q17.run (q26.run (q34.run q197))))) (q19 (q26.run (q34.run q197))).K) (Matrix (q8 (q11.run (q17.run (q26.run
                                    (q34.run q197))))) (q14 (q17.run (q26.run (q34.run q197)))) (q19 (q26.run (q34.run q197))).K) (Matrix (q2 (q5.run (q11.run (q17.run (q26.run (q34.run q197)))))) (q14 (q17.run (q26.run (q34.run q197))))
                                    (q19 (q26.run (q34.run q197))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q5.run (q11.run (q17.run (q26.run (q34.run q197)))))) (q8 (q11.run (q17.run (q26.run (q34.run q197))))) (q14 (q17.run
                                    (q26.run (q34.run q197)))) ((q19 (q26.run (q34.run q197))).K) (Fintype.ofFinite (q8 (q11.run (q17.run (q26.run (q34.run q197)))))) _ _) (q27 (q34.run q197)) (q35 q197))) (rowPrice (q27
                                    (q34.run q197)) + rowPrice (q35 q197))) := (fun (q197 : ShelfModel.Sample) => let q198 := (q26.run (q34.run q197) :); (@q0 _ (q6 (q11.run (q17.run q198))) _ (q12 (q17.run q198)) _ (q18 q198) (q19 q198)
        (q27 (q34.run q197)) (q35 q197) :) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q196 q200) :) :); (Transfer.discharge _ _ q37 _ _ q33 q202 :) :); (Transfer.discharge _ _ q29 _ _ q25 q203 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) StationField) q204 :) :); (Transfer.dischargeProof _ _ _ l _ q16 q206 :) :); (Transfer.dischargeFixed _ _ _ _ _ q13 q207 :) :);
        (Transfer.dischargeProof _ _ _ j _ q10 q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q209 :) :); (Transfer.dischargeProof _ _ _ i _ q4 q210 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q211 :)
      exact Transfer.doneClose _ _ q213); clear k I J price_mul i j L l A B; intro I i J j L l k A B)
  let := Fintype.ofFinite J
  exact rowPrice_mul ..

end NF

end OAI.NumberTheory.RankCircuits.Square
